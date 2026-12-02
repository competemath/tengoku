#!/usr/bin/env python3
"""Take one generated library all the way: source -> compiled -> exported per module -> checked in chunks -> joined.

    run_case.py --shape S --size N --work DIR --exporter BIN [--target-nodes 1500000] [--budget-minutes 300]

Writes DIR/result.json. A case passes only if every stage finished and the join accepted the library with its
target theorem proved. Whatever happens, the result says which stage it stopped at and what each stage cost,
so a failure is as informative as a pass. Tools come from $SPLITTER, $BOOKKEEPER, $NANODA.
"""
import argparse
import json
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import pipeline  # noqa: E402

AXIOMS = "propext,Classical.choice,Quot.sound,sorryAx,Lean.ofReduceBool,Lean.ofReduceNat,Lean.trustCompiler"


def limit_memory(gb):
    """For Popen's preexec_fn: this process and what it starts may use at most `gb` of address space, so one that
    needs more fails on its own instead of taking the runner down."""
    def set_limit():
        import resource

        cap = int(gb * (1 << 30))
        resource.setrlimit(resource.RLIMIT_AS, (cap, cap))

    return set_limit if sys.platform.startswith("linux") else None


def add_swap(work, want_gb=64):
    """Disk as extra memory, for the one thing that does not fit in the runner's RAM. Returns the GB added (0 if none).
    Under relay.py the same disk must also hold the frozen job, so less of it is made into memory ($RELAY_SWAP_GB)."""
    if not sys.platform.startswith("linux"):
        return 0
    want_gb = int(os.environ.get("RELAY_SWAP_GB") or want_gb)
    free_gb = os.statvfs(work).f_bavail * os.statvfs(work).f_frsize / (1 << 30)
    gb = int(min(want_gb, free_gb - 12))
    path = os.path.join(work, "swapfile")
    if gb < 4 or os.path.exists(path):
        return 0
    cmds = [["sudo", "fallocate", "-l", f"{gb}G", path], ["sudo", "chmod", "600", path], ["sudo", "mkswap", path], ["sudo", "swapon", path]]
    return gb if all(subprocess.run(c, capture_output=True).returncode == 0 for c in cmds) else 0


def crossable(yes):
    """Under relay.py: say whether the job may be carried on by another kind of processor right now. Yes while
    compiling and exporting (what they produce is checked afterwards anyway); no once the kernel check starts."""
    path = os.environ.get("RELAY_CROSSABLE")
    if path and yes:
        open(path, "w").close()
    elif path and os.path.exists(path):
        os.remove(path)


SHIM = """#!/usr/bin/env python3
# UNTRUSTED. Stands where Lake expects `lean`. Lake asks every compile for an editor index (`-i file.ilean`);
# writing it rescans a line once per reference, so one long line costs quadratic time (32 of 39 s on a
# 10,000-part proof). The pipeline has no use for the index: compile without it and leave an empty one.
import subprocess, sys
REAL = %r
args, out, ilean, i = sys.argv[1:], [], None, 0
while i < len(args):
    if args[i] == "-i" and i + 1 < len(args):
        ilean, i = args[i + 1], i + 2
        continue
    out.append(args[i])
    i += 1
rc = subprocess.call([REAL] + out)
if ilean and rc == 0:
    open(ilean, "w").write('{"version":4,"module":"","directImports":[],"references":{},"decls":{}}')
sys.exit(rc)
"""


def lean_shim(work, proj):
    """A directory that looks like the Lean toolchain, with our wrapper where `lean` is. Returns (lake, env) to
    build with it: Lake then calls the wrapper once per module (LAKE_OVERRIDE_LEAN, LEAN_SYSROOT)."""
    real = subprocess.run(["lean", "--print-prefix"], cwd=proj, capture_output=True, text=True).stdout.strip()
    shim = os.path.join(work, "toolchain-shim")
    if not os.path.isdir(shim):
        os.makedirs(os.path.join(shim, "bin"))
        for d in os.listdir(real):
            if d != "bin":
                os.symlink(os.path.join(real, d), os.path.join(shim, d))
        for b in os.listdir(os.path.join(real, "bin")):
            if b != "lean":
                os.symlink(os.path.join(real, "bin", b), os.path.join(shim, "bin", b))
        with open(os.path.join(shim, "bin", "lean"), "w") as f:
            f.write(SHIM % os.path.join(real, "bin", "lean"))
        os.chmod(os.path.join(shim, "bin", "lean"), 0o755)
    return os.path.join(real, "bin", "lake"), dict(os.environ, LAKE_OVERRIDE_LEAN="true", LEAN_SYSROOT=shim)


def stage(cmd, cwd=None, timeout=None, env=None, mem_gb=None):
    """Run one stage; returns (ok, record) where record has seconds, peak memory and the end of the output."""
    start = time.time()
    p = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace", env=env, start_new_session=True,
                         preexec_fn=limit_memory(mem_gb) if mem_gb else None)
    try:
        out, _ = p.communicate(timeout=timeout)
        timed_out = False
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, 9)
        out, _ = p.communicate()
        timed_out = True
    import resource

    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss * (1 if sys.platform == "darwin" else 1024)
    rec = {"seconds": round(time.time() - start, 1), "exit": p.returncode, "timed_out": timed_out, "peak_rss_bytes_so_far": rss, "tail": out[-600:],
           "first_errors": [line.strip()[:300] for line in out.splitlines() if "error" in line][:4]}
    return (p.returncode == 0 and not timed_out), rec, out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--shape", required=True)
    ap.add_argument("--size", type=int, required=True)
    ap.add_argument("--work", required=True)
    ap.add_argument("--exporter", required=True)
    ap.add_argument("--target-nodes", type=int, default=1_500_000)
    ap.add_argument("--budget-minutes", type=float, default=300)
    ap.add_argument("--mem-cap-gb", type=float, default=12)
    args = ap.parse_args()
    work = os.path.abspath(args.work)
    os.makedirs(work, exist_ok=True)
    deadline = time.time() + args.budget_minutes * 60
    left = lambda: max(60, deadline - time.time())  # noqa: E731
    result = {"shape": args.shape, "size": args.size, "pass": False, "stopped_at": None, "stages": {}}

    def finish(stopped_at=None):
        result["stopped_at"] = stopped_at
        result["pass"] = stopped_at is None
        result["total_seconds"] = round(sum(s.get("seconds", 0) for s in result["stages"].values()), 1)
        json.dump(result, open(os.path.join(work, "result.json"), "w"), indent=1)
        print(json.dumps({k: result[k] for k in ("shape", "size", "pass", "stopped_at", "total_seconds")}))
        sys.exit(0 if result["pass"] else 1)

    crossable(True)
    proj = os.path.join(work, "lib")
    ok, rec, out = stage([sys.executable, os.path.join(HERE, "gen.py"), args.shape, str(args.size), proj])
    if not ok:
        result["stages"]["generate"] = rec
        finish("generate")
    result["source"] = json.loads(out)
    result["stages"]["generate"] = {"seconds": rec["seconds"]}

    # Compile under a memory limit first. If that fails for want of memory or time, compile again with Lean's own
    # kernel switched off (debug.skipKernelTC): the compiler then only elaborates, and a computation that Lean's
    # kernel would have run inside the compiler is left to the independent checker, which checks every declaration
    # anyway. The result says so (lean_kernel_skipped): for those declarations there is one kernel's word, not two.
    # If it still does not fit (a declaration that is enormous to elaborate), once more with disk as extra memory.
    lake, lake_env = lean_shim(work, proj)   # compile through the wrapper: no editor index
    result["editor_index_skipped"] = True
    ok, rec, _ = stage([lake, "build"], cwd=proj, env=lake_env, timeout=left(), mem_gb=args.mem_cap_gb)
    if not ok and not rec["timed_out"] and not any("Unknown" in e for e in rec["first_errors"]):
        result["stages"]["compile_first_try"] = rec
        with open(os.path.join(proj, "lakefile.toml"), "a") as f:
            f.write('weakLeanArgs = ["-Ddebug.skipKernelTC=true"]\n')
        result["lean_kernel_skipped"] = True
        ok, rec, _ = stage([lake, "build"], cwd=proj, env=lake_env, timeout=left(), mem_gb=args.mem_cap_gb)
        if not ok and not rec["timed_out"]:
            result["stages"]["compile_kernel_off"] = rec
            swap = add_swap(work)
            result["swap_gb"] = swap
            if swap:
                # still under a limit (memory plus the disk just added): past it the compile fails; it must never take the runner down
                ok, rec, _ = stage([lake, "build"], cwd=proj, env=lake_env, timeout=left(), mem_gb=args.mem_cap_gb + swap)
    result["stages"]["compile"] = rec
    if not ok:
        finish("compile")

    ok, rec, out = stage(["lean", "--print-libdir"], cwd=proj)
    libdir = out.strip().splitlines()[-1]
    exports = os.path.join(work, "exports")
    ok, rec, out = stage(
        [sys.executable, os.path.join(os.path.dirname(HERE), "olean-export", "export_modules.py"), "--lib", os.path.join(proj, ".lake/build/lib/lean"), "--lib", libdir, "--root", "Stress", "--exporter", args.exporter, "--out", exports, "--jobs", "4"],
        timeout=left(),
    )
    result["stages"]["export"] = rec
    if not ok:
        finish("export")
    result["stages"]["export"]["detail"] = json.loads(out.strip().splitlines()[-1])

    modules = [os.path.basename(x) for x in open(os.path.join(exports, "modules.list")).read().split()]
    first_stress = next(i for i, m in enumerate(modules) if m.startswith("Stress"))
    tables, w = os.path.join(work, "tables"), os.path.join(work, "w")
    ok, rec, out = stage([os.environ["SPLITTER"], "ingest-modules", os.path.join(exports, "modules.list"), tables, "--delete-inputs"], timeout=left())
    result["stages"]["ingest"] = rec
    if not ok:
        finish("ingest")
    ing = json.loads(out.strip().splitlines()[-1])
    result["stages"]["ingest"]["detail"] = {k: ing[k] for k in ("decl_lines", "exprs", "bytes", "modules")}

    crossable(False)  # from here on the trusted programs run: checker, bookkeeper, join
    py = [sys.executable, os.path.join(os.path.dirname(HERE), "pipeline.py")]
    plan_cmd = py + ["plan", "--tables", tables, "--work", w, "--target-nodes", str(args.target_nodes)]
    # Shapes that are about one file using another are cut at file boundaries, so the use always crosses chunks.
    if args.shape in ("unfold", "chain", "defcone", "fanin", "modules") and len(modules) - first_stress <= 400:
        plan_cmd += ["--one-per-module-from", str(first_stress)]
    ok, rec, _ = stage(plan_cmd)
    ok, rec, _ = stage(py + ["chunks", "--tables", tables, "--work", w, "--threads", "4", "--mem-cap-gb", str(args.mem_cap_gb), "--budget-minutes", str(left() / 60), "--tag", "all"], timeout=left() + 600)
    if not ok:
        # Chunks that could not be checked within the runner's memory: once more with disk as extra memory.
        # Accepted chunks keep their receipts; only the others are tried again.
        swap = result.get("swap_gb") or add_swap(work)
        result["swap_gb"] = swap
        if swap:
            result["stages"]["check_first_try"] = {k: rec[k] for k in ("seconds", "exit", "timed_out")}
            ok, rec, _ = stage(py + ["chunks", "--tables", tables, "--work", w, "--threads", "1", "--mem-cap-gb", str(args.mem_cap_gb + swap), "--budget-minutes", str(left() / 60), "--tag", "all"], timeout=left() + 600)
    rows = [json.loads(line) for line in open(os.path.join(w, "chunks-all.jsonl"))] if os.path.exists(os.path.join(w, "chunks-all.jsonl")) else []
    plan = json.load(open(os.path.join(w, "plan.json")))["chunks"]
    kernel = [(t.get("receipt") or {}).get("kernel") or {} for r in rows for t in r["tries"]]
    rec["detail"] = {
        "chunks": len(plan),
        "chunks_accepted": sum(1 for r in rows if r["ok"]),
        "tries": sum(len(r["tries"]) for r in rows),
        "pieces": sum(len(r.get("pieces") or []) for r in rows),
        "endings": {e: sum(1 for r in rows for t in r["tries"] if t.get("ended") == e) for e in ("accepted", "refused", "stack", "memory")},
        "kernel_peak_rss_bytes": max([k.get("peak_rss_bytes", 0) for k in kernel] or [0]),
        "chunk_bytes": sum((r["tries"][-1].get("emit") or {}).get("bytes", 0) for r in rows),
    }
    rec["tail"] = rec["tail"][-300:]
    result["stages"]["check"] = rec
    if not ok:
        finish("check")

    target = ",".join(result["source"]["targets"])
    ok, rec, out = stage(py + ["join", "--work", w, "--permitted", AXIOMS, "--targets", target])
    result["stages"]["join"] = rec
    if os.path.exists(os.path.join(w, "report.json")):
        rep = json.load(open(os.path.join(w, "report.json")))
        result["stages"]["join"]["detail"] = {k: rep[k] for k in ("verdict", "reason", "names", "table_digest", "targets")}
    finish(None if ok else "join")


if __name__ == "__main__":
    main()
