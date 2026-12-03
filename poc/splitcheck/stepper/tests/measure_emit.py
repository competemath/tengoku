#!/usr/bin/env python3
"""Measure the streaming route (`step_emit`) on one generated case.

    measure_emit.py <build-dir> <work-dir> <case> <size> <stage> [--chunk N] [--val-chunk K] [--part-bytes B]
                    [--budget SECONDS] [--no-orig]

Stages (run them in this order; each is one or several short commands, results accumulate in
<work-dir>/result.json):
  gen    compile the definitions, then run the generator (`step_emit`): its time and peak memory, next
         to the same process doing nothing (baseline)
  parts  compile the part files in order, kernel ON, one process each: time and peak memory of each.
         Stops after --budget seconds (default 140); run again to continue.
  final  compile the module with the real theorem (kernel ON) and `#print axioms`; compare its statement
         with the one of the ORIGINAL source (`by decide +kernel`, compiled with the kernel off);
         replay the first, middle and last part with `checkone` (time per piece, largest piece alone)
         and with the toolchain's `leanchecker`.
Only one Lean process runs at a time. Nothing is printed from the environment.
"""
import json, os, re, subprocess, sys, time, glob

SYSROOT = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.34.0-rc2")

DEFS = """namespace Stress
def spin : Nat → Bool → Bool
  | 0, b => b
  | n+1, true => spin n false
  | n+1, false => spin n true
inductive U where | z | s (u : U)
def U.add : U → U → U
  | a, .z => a
  | a, .s b => .s (U.add a b)
def U.pow2 : Nat → U
  | 0 => .s .z
  | n+1 => U.add (U.pow2 n) (U.pow2 n)
def U.even : U → Bool
  | .z => true
  | .s .z => false
  | .s (.s u) => U.even u
def upto : Nat → List Nat
  | 0 => []
  | n+1 => n :: upto n
def rev : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => rev xs (x :: acc)
def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs
end Stress
"""
STMT = {"spin": "Stress.spin {n} true = true",
        "compute": "Stress.U.even (Stress.U.pow2 {n}) = true",
        "list": "Stress.sum (Stress.rev (Stress.upto {n}) []) = {v}"}
THM = {"spin": "Stress.spun", "compute": "Stress.compute", "list": "Stress.listed"}


def run(cmd, env, cwd, timeout=170):
    """Run under /usr/bin/time -l; return (exit code, seconds, peak RSS in MB, output, peak footprint in MB).
    RSS counts every resident page, including pages of mapped .olean files (shared, reclaimable);
    "peak memory footprint" is the process's own (private) memory."""
    t0 = time.time()
    try:
        p = subprocess.run(["/usr/bin/time", "-l"] + cmd, env=env, cwd=cwd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return (-1, timeout, None, "TIMEOUT", None)
    dt = time.time() - t0
    m = re.search(r"(\d+)\s+maximum resident set size", p.stderr)
    rss = int(m.group(1)) / 1e6 if m else None
    m = re.search(r"(\d+)\s+peak memory footprint", p.stderr)
    foot = int(m.group(1)) / 1e6 if m else None
    err = "\n".join(l for l in p.stderr.splitlines() if not re.match(r"^\s+\d", l) and "real" not in l)
    return (p.returncode, round(dt, 2), round(rss, 1) if rss else None, (p.stdout + err).strip(), round(foot, 1) if foot else None)


def main():
    build, work, case, size, stage = sys.argv[1], os.path.abspath(sys.argv[2]), sys.argv[3], int(sys.argv[4]), sys.argv[5]
    opts = sys.argv[6:]
    def opt(name, default):
        return int(opts[opts.index(name) + 1]) if name in opts else default
    chunk, vchunk, pbytes, budget = opt("--chunk", 1000), opt("--val-chunk", 256), opt("--part-bytes", 3000000), opt("--budget", 140)
    sblock = opt("--stack-block", 20000)
    os.makedirs(os.path.join(work, "Stress"), exist_ok=True)
    with open(os.path.join(work, "lean-toolchain"), "w") as f:
        f.write("leanprover/lean4:v4.34.0-rc2\n")
    lib = os.path.join(build, ".lake/build/lib/lean")
    env = {"PATH": SYSROOT + "/bin:/usr/bin:/bin", "LEAN_SYSROOT": SYSROOT, "HOME": os.environ["HOME"],
           "LEAN_PATH": lib + ":" + work}
    gen_lean = ["lean", "--load-dynlib=" + os.path.join(lib, "stepper_StepLoad.dylib"), "--load-dynlib=" + os.path.join(lib, "stepper_Stepper.dylib")]
    part_lean = ["lean", "--load-dynlib=" + os.path.join(lib, "stepper_StepLoad.dylib")]
    checkone = os.path.join(build, ".lake/build/bin/checkone")
    stmt = STMT[case].replace("{n}", str(size)).replace("{v}", str(size * (size - 1) // 2))
    thm = THM[case]
    rpath = os.path.join(work, "result.json")
    R = json.load(open(rpath)) if os.path.exists(rpath) else {"case": case, "size": size, "chunk": chunk, "val_chunk": vchunk, "part_bytes": pbytes}

    def save():
        with open(rpath, "w") as f:
            json.dump(R, f, indent=1)

    def rec(key, r, quiet=False):
        R[key] = {"exit": r[0], "s": r[1], "rss_mb": r[2], "foot_mb": r[4], "out": r[3][-500:].replace(work, "<work>")}
        if not quiet:
            print(key, R[key], flush=True)
        save()
        return r

    def write(name, text):
        with open(os.path.join(work, name), "w") as f:
            f.write(text)

    if stage == "gen":
        write("Stress/Defs.lean", DEFS)
        rec("defs_compile", run(["lean", "-o", "Stress/Defs.olean", "Stress/Defs.lean"], env, work))
        stats = os.path.join(work, "stats.jsonl")
        if os.path.exists(stats):
            os.remove(stats)
        head = (f"import Stepper\nimport Stress.Defs\nset_option stepper.chunk {chunk}\nset_option stepper.valChunk {vchunk}\n"
                f"set_option stepper.partBytes {pbytes}\nset_option stepper.stackBlock {sblock}\nset_option stepper.stats \"{stats}\"\n")
        if "--no-check" in opts:
            head += "set_option stepper.emitCheck false\n"
        write("GenBase.lean", head)
        write("Gen.lean", head + f"step_emit {thm} \"{work}\" Stress.Parts : {stmt}\n")
        rec("gen_baseline", run(gen_lean + ["GenBase.lean"], env, work))
        rec("gen", run(gen_lean + ["Gen.lean"], env, work))
        if os.path.exists(stats):
            R["stepper"] = json.loads(open(stats).readline())
            print("stepper", R["stepper"], flush=True)
        parts = glob.glob(os.path.join(work, "Stress/Parts/P*.lean"))
        R["n_parts"] = len(parts)
        R["parts_source_bytes"] = sum(os.path.getsize(p) for p in parts)
        R["parts"] = {}
        save()
    elif stage == "parts":
        write("PartBase.lean", "import StepLoad\nimport Stress.Defs\n")
        if "part_baseline" not in R:
            rec("part_baseline", run(part_lean + ["PartBase.lean"], env, work))
        t0 = time.time()
        for k in range(R["n_parts"]):
            if str(k) in R["parts"]:
                continue
            if time.time() - t0 > budget:
                print(f"budget used; {len(R['parts'])} of {R['n_parts']} parts done; run again", flush=True)
                break
            r = run(part_lean + ["-o", f"Stress/Parts/P{k}.olean", f"Stress/Parts/P{k}.lean"], env, work)
            if r[0] != 0:
                print(f"PART {k} FAILED: {r[3][-400:]}", flush=True)
                R["part_failed"] = k
                save()
                sys.exit(1)
            R["parts"][str(k)] = {"s": r[1], "rss_mb": r[2], "foot_mb": r[4], "olean_bytes": os.path.getsize(os.path.join(work, f"Stress/Parts/P{k}.olean")),
                                  "source_bytes": os.path.getsize(os.path.join(work, f"Stress/Parts/P{k}.lean"))}
            save()
        else:
            ps = R["parts"].values()
            print("all parts done:", len(ps), "total s", round(sum(p["s"] for p in ps), 1), "max rss", max(p["rss_mb"] for p in ps),
                  "max footprint", max(p["foot_mb"] for p in ps), flush=True)
    elif stage == "final":
        rec("umbrella_compile", run(["lean", "-o", "Stress/Parts.olean", "Stress/Parts.lean"], env, work))
        write("Main.lean", f"import Stress.Defs\nimport Stress.Parts\ntheorem {thm} : {stmt} := {thm}._stepped\n#print axioms {thm}\n")
        rec("main_compile", run(["lean", "-o", "Main.olean", "Main.lean"], env, work))
        rec("main_type", run([checkone, "Main", "--type", thm], env, work))
        if "--no-orig" not in opts:
            write("Orig.lean", f"import Stress.Defs\nset_option debug.skipKernelTC true\nset_option maxHeartbeats 0 in\ntheorem {thm} : {stmt} := by decide +kernel\n")
            rec("orig_compile_kernel_off", run(["lean", "-o", "Orig.olean", "Orig.lean"], env, work))
            rec("orig_type", run([checkone, "Orig", "--type", thm], env, work))
            R["same_statement"] = R["orig_type"]["out"] == R["main_type"]["out"] and R["orig_type"]["exit"] == 0
            print("same_statement", R["same_statement"], flush=True)
        n = R["n_parts"]
        sample = sorted(set(range(n)) if n <= 6 else {0, n // 2, n - 1})
        R["replay"] = {}
        for k in sample:
            mod = f"Stress.Parts.P{k}"
            b = run([checkone, mod, "--none"], env, work)
            a = run([checkone, mod, "--all"], env, work)
            j = json.loads(a[3].splitlines()[-1]) if a[0] == 0 else {}
            e = {"baseline_rss_mb": b[2], "all_rss_mb": a[2], "baseline_foot_mb": b[4], "all_foot_mb": a[4], "all": j}
            if j.get("max_decl"):
                o = run([checkone, mod, j["max_decl"]], env, work)
                jo = json.loads(o[3].splitlines()[-1]) if o[0] == 0 else {}
                e["largest_alone_ms"] = jo.get("max_ms"); e["largest_alone_rss_mb"] = o[2]; e["largest_alone_foot_mb"] = o[4]
            lc = run(["leanchecker", mod], env, work)
            e["leanchecker"] = {"exit": lc[0], "s": lc[1], "rss_mb": lc[2], "foot_mb": lc[4], "out": lc[3][-300:].replace(work, "<work>")}
            R["replay"][str(k)] = e
            print("replay part", k, e, flush=True)
            save()
        rec("leanchecker_main", run(["leanchecker", "Main"], env, work))
    save()


main()
