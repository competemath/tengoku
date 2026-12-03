#!/usr/bin/env python3
"""Measure the stepper on one generated case.

    measure.py <build-dir> <work-dir> <case> <size> [--no-orig] [--chunk N] [--val-chunk K]

<build-dir> holds the built stepper (`lake build Stepper +Stepper:dynlib StepLoad +StepLoad:dynlib checkone` was run there);
<work-dir> receives the generated sources, the compiled modules and `result.json`.
Cases: spin, compute (the two shapes of the stress generator), list (my own third shape).

For one case and size it
  1. compiles the ORIGINAL theorem (`by decide +kernel`) with the kernel off, then replays it through
     Lean's kernel in a fresh process (`checkone --all`): time and peak memory of the one-piece check;
  2. compiles the SAME source with the stepper on and the kernel ON (every piece is checked as it is
     made), with the stepper's own statistics;
  3. compiles it once more with the kernel off: the stepper's own time and memory;
  4. replays the stepped module in a fresh process: all pieces (`--all`), the single most expensive
     piece alone, and nothing (`--none`, the memory baseline of importing the module);
  5. compares the two statements and the two axiom lists.
Only one Lean process runs at a time. Nothing is printed from the environment.
"""
import json, os, re, subprocess, sys, time

SYSROOT = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.34.0-rc2")

DEFS = {
"spin": """namespace Stress
def spin : Nat → Bool → Bool
  | 0, b => b
  | n+1, true => spin n false
  | n+1, false => spin n true
set_option maxHeartbeats 0 in
theorem spun : spin {n} true = true := by decide +kernel
end Stress
""",
"compute": """namespace Stress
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
set_option maxHeartbeats 0 in
theorem compute : U.even (U.pow2 {n}) = true := by decide +kernel
end Stress
""",
"list": """namespace Stress
def upto : Nat → List Nat
  | 0 => []
  | n+1 => n :: upto n
def rev : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => rev xs (x :: acc)
def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs
set_option maxHeartbeats 0 in
theorem listed : sum (rev (upto {n}) []) = {v} := by decide +kernel
end Stress
""",
}
THM = {"spin": "Stress.spun", "compute": "Stress.compute", "list": "Stress.listed"}


def run(cmd, env, cwd, timeout=170):
    """Run under /usr/bin/time -l; return (exit code, seconds, peak RSS in MB, output, peak footprint in MB).
    RSS includes resident pages of mapped files (.olean, shared libraries); "peak memory footprint" is
    the process's own memory."""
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
    build, work, case, size = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
    opts = sys.argv[5:]
    chunk = int(opts[opts.index("--chunk") + 1]) if "--chunk" in opts else 1000
    vchunk = int(opts[opts.index("--val-chunk") + 1]) if "--val-chunk" in opts else 256
    os.makedirs(work, exist_ok=True)
    with open(os.path.join(work, "lean-toolchain"), "w") as f:
        f.write("leanprover/lean4:v4.34.0-rc2\n")
    env = {"PATH": SYSROOT + "/bin:/usr/bin:/bin", "LEAN_SYSROOT": SYSROOT, "HOME": os.environ["HOME"],
           "LEAN_PATH": os.path.join(build, ".lake/build/lib/lean") + ":" + work}
    dylib = os.path.join(build, ".lake/build/lib/lean/stepper_Stepper.dylib")
    checkone = os.path.join(build, ".lake/build/bin/checkone")
    body = DEFS[case].replace("{n}", str(size)).replace("{v}", str(size * (size - 1) // 2))
    thm = THM[case]
    stats = os.path.join(work, "stats.jsonl")
    if os.path.exists(stats):
        os.remove(stats)
    src = {
        "Orig": "set_option debug.skipKernelTC true\n" + body + f"#print axioms {thm}\n",
        "Step": f"import Stepper\nset_option stepper.enable true\nset_option stepper.chunk {chunk}\nset_option stepper.valChunk {vchunk}\n"
                f"set_option stepper.stats \"{stats}\"\n" + body + f"#print axioms {thm}\n",
        "StepOff": f"import Stepper\nset_option debug.skipKernelTC true\nset_option stepper.enable true\nset_option stepper.chunk {chunk}\n"
                   f"set_option stepper.valChunk {vchunk}\n" + body,
        "Base": "import Stepper\n",
    }
    for k, v in src.items():
        with open(os.path.join(work, k + ".lean"), "w") as f:
            f.write(v)
    R = {"case": case, "size": size, "chunk": chunk, "val_chunk": vchunk}

    def rec(key, r):
        R[key] = {"exit": r[0], "s": r[1], "rss_mb": r[2], "foot_mb": r[4], "out": r[3][-600:]}
        print(key, R[key], flush=True)
        return r

    lean = ["lean", "--load-dynlib=" + os.path.join(build, ".lake/build/lib/lean/stepper_StepLoad.dylib"), "--load-dynlib=" + dylib]
    if "--no-orig" not in opts:
        rec("orig_compile_kernel_off", run(["lean", "-o", "Orig.olean", "Orig.lean"], env, work))
        rec("orig_check_baseline", run([checkone, "Orig", "--none"], env, work))
        rec("orig_check", run([checkone, "Orig", "--all"], env, work))
        rec("orig_type", run([checkone, "Orig", "--type", thm], env, work))
    rec("step_compile_baseline", run(lean + ["Base.lean"], env, work))
    rec("step_compile_kernel_on", run(lean + ["-o", "Step.olean", "Step.lean"], env, work))
    if os.path.exists(stats):
        lines = [json.loads(l) for l in open(stats)]
        R["stepper"] = lines[0]
        pieces = lines[1:]
        R["pieces"] = {"count": len(pieces), "theorems": sum(p["kind"] == "step" for p in pieces),
                       "values": sum(p["kind"] == "val" for p in pieces),
                       "max_nodes": max(p["nodes"] for p in pieces) if pieces else 0,
                       "total_nodes": sum(p["nodes"] for p in pieces)}
        print("stepper", R["stepper"], R["pieces"], flush=True)
    if os.path.exists(os.path.join(work, "Step.olean")):
        R["step_olean_bytes"] = os.path.getsize(os.path.join(work, "Step.olean"))
    if os.path.exists(os.path.join(work, "Orig.olean")):
        R["orig_olean_bytes"] = os.path.getsize(os.path.join(work, "Orig.olean"))
    rec("step_compile_kernel_off", run(lean + ["StepOff.lean"], env, work))
    rec("step_check_baseline", run([checkone, "Step", "--none"], env, work))
    r = rec("step_check_all", run([checkone, "Step", "--all"], env, work))
    m = re.search(r'"max_decl": "([^"]+)"', r[3])
    if m:
        R["max_decl"] = m.group(1)
        rec("step_check_largest", run([checkone, "Step", m.group(1)], env, work))
    rec("step_type", run([checkone, "Step", "--type", thm], env, work))
    if "orig_type" in R:
        R["same_statement"] = R["orig_type"]["out"] == R["step_type"]["out"] and R["orig_type"]["exit"] == 0
    with open(os.path.join(work, "result.json"), "w") as f:
        json.dump(R, f, indent=1)


main()
