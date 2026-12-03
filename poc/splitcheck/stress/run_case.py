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
    if os.environ.get("SWAP_KIND") == "zram" and not os.path.exists(os.path.join(work, "zram")):
        got = add_zram(work)
        if got:
            return got
    want_gb = int(os.environ.get("RELAY_SWAP_GB") or want_gb)
    free_gb = os.statvfs(work).f_bavail * os.statvfs(work).f_frsize / (1 << 30)
    gb = int(min(want_gb, free_gb - 12))
    path = os.path.join(work, "swapfile")
    if gb < 4 or os.path.exists(path):
        return 0
    cmds = [["sudo", "fallocate", "-l", f"{gb}G", path], ["sudo", "chmod", "600", path], ["sudo", "mkswap", path], ["sudo", "swapon", path]]
    return gb if all(subprocess.run(c, capture_output=True).returncode == 0 for c in cmds) else 0


def add_zram(work, size_gb=96):
    """Compressed memory instead of disk: pages the job is not using are kept compressed in RAM (zram), which is
    far faster than reading them back from disk and holds as many times RAM as the pages compress (a checker's
    heap of terms: several times, to be measured). `size_gb` is how much uncompressed memory it may take in; what
    it really holds must still fit in RAM. Returns size_gb, or 0 if the kernel module is not there."""
    run = lambda c: subprocess.run(c, capture_output=True, text=True)
    if run(["sudo", "modprobe", "zram"]).returncode != 0:
        run(["sudo", "apt-get", "install", "-y", "-qq", "linux-modules-extra-" + os.uname().release])
        if run(["sudo", "modprobe", "zram"]).returncode != 0:
            return 0
    dev = run(["sudo", "zramctl", "--find", "--size", f"{size_gb}G", "--algorithm", "zstd"]).stdout.strip()
    if not dev or run(["sudo", "mkswap", dev]).returncode != 0 or run(["sudo", "swapon", "-p", "100", dev]).returncode != 0:
        return 0
    open(os.path.join(work, "zram"), "w").write(dev)
    _zram_sampler(work)
    return size_gb


_zram_peak = {}


def _zram_sampler(work, every=10):
    """Keep the largest reading of the compressed memory while the job runs (read only at the end, it shows what
    is left after the checker has exited, not what it needed)."""
    import threading

    def loop():
        while True:
            now = zram_now(work)
            if now and now["stored_bytes"] > _zram_peak.get("stored_bytes", -1):
                _zram_peak.clear()
                _zram_peak.update(now)
            time.sleep(every)
    threading.Thread(target=loop, daemon=True).start()


def zram_stats(work):
    """The peak while the job ran (stored, compressed, held, ratio at that moment) and the reading now."""
    return {"peak": dict(_zram_peak) or None, "at_end": zram_now(work)}


def zram_now(work):
    """How much is in the compressed memory now: bytes of pages stored, bytes they occupy."""
    try:
        dev = open(os.path.join(work, "zram")).read().strip()
        out = subprocess.run(["zramctl", "--bytes", "--noheadings", "--output", "DATA,COMPR,TOTAL", dev], capture_output=True, text=True).stdout.split()
        data, compr, total = (int(x) for x in out[:3])
        return {"stored_bytes": data, "compressed_bytes": compr, "held_bytes": total, "ratio": round(data / compr, 2) if compr else None}
    except (OSError, ValueError):
        return None


def crossable(yes):
    """Under relay.py: say whether the job may be carried on by another kind of processor right now. Yes while
    compiling and exporting (what they produce is checked afterwards anyway); no once the kernel check starts."""
    path = os.environ.get("RELAY_CROSSABLE")
    if path and yes:
        open(path, "w").close()
    elif path and os.path.exists(path):
        os.remove(path)


SHIM = """#!/usr/bin/env python3
# UNTRUSTED. Stands where Lake expects `lean`.
#  * With $FRUGAL_BIN set, a compile goes to the frugal front end (frugal/Frugal.lean): one command at a time,
#    and when it holds too much it saves its state and exits with 75 to be started again in a fresh process.
#  * Otherwise the real lean compiles, without the editor index Lake asks for (`-i file.ilean`): writing it
#    rescans a line once per reference, so one long line costs quadratic time (32 of 39 s on a 10,000-part proof),
#    and nothing in the pipeline reads it. An empty one is left in its place.
import os, subprocess, sys
REAL = %r
args = sys.argv[1:]
if "-o" not in args or not any(a.endswith(".lean") for a in args):
    os.execv(REAL, [REAL] + args)
frugal = os.environ.get("FRUGAL_BIN")
if frugal:
    rc = 75
    while rc == 75:
        rc = subprocess.call([frugal] + args)
    sys.exit(rc)
out, ilean, i = [], None, 0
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


def in_cgroup(cmd, env, mem_gb, swap_gb):
    """The command inside its own memory group: at most mem_gb of RAM and swap_gb of disk-as-memory, counted as
    memory really used. (An address-space limit is the wrong measure for a compiler: stock lean failed under
    14 GB of address space while using 7.7 GB, and the frugal front end maps its state files.)"""
    keep = ("PATH", "HOME", "LAKE_OVERRIDE_LEAN", "LEAN_SYSROOT", "FRUGAL_BIN", "FRUGAL_MAX_MB", "FRUGAL_MAX_COMMANDS", "ELAN_HOME", "LANG")
    passed = [f"{k}={v}" for k, v in (env or os.environ).items() if k in keep or k.startswith("FRUGAL_")]
    return ["sudo", "systemd-run", "--quiet", "--scope", "-p", f"MemoryMax={int(mem_gb)}G", "-p", f"MemorySwapMax={int(swap_gb)}G",
            f"--uid={os.getuid()}", f"--gid={os.getgid()}", "env"] + passed + cmd


def stage(cmd, cwd=None, timeout=None, env=None, mem_gb=None, cgroup=None):
    """Run one stage; returns (ok, record) where record has seconds, peak memory and the end of the output.
    `mem_gb` limits address space; `cgroup=(ram_gb, swap_gb)` limits memory really used (Linux with systemd)."""
    start = time.time()
    if cgroup and sys.platform.startswith("linux"):
        cmd, mem_gb = in_cgroup(cmd, env, *cgroup), None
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


def second_kernel(result, proj, lake, lake_env, args, left):
    """Lean's own kernel as a pass of its own, for a library that was compiled with that kernel off.

    The verdict that counts has been given (the independent checker accepted every chunk). This gives the library
    its second kernel back: `leanchecker` replays each compiled module's declarations through Lean's kernel. It is
    a separate job over files that are already written, so it can be limited, repeated and, later, cut up like
    the check stage. Recorded as result["lean_kernel"], never as a reason for the case to fail: "accepted",
    "refused" (Lean's kernel says a declaration is wrong: that would be news), or "no verdict" (it ran out of
    memory or time, which says nothing about the library)."""
    lib = os.path.join(proj, ".lake", "build", "lib", "lean")
    mods = sorted(os.path.relpath(os.path.join(d, f), lib)[: -len(".olean")].replace(os.sep, ".")
                  for d, _, fs in os.walk(lib) for f in fs if f.endswith(".olean"))
    checker = os.path.join(os.path.dirname(lake), "leanchecker")
    if not mods or not os.path.exists(checker):
        result["lean_kernel"] = {"verdict": "not run", "why": "no leanchecker in this toolchain" if mods else "no modules"}
        return
    swap = result.get("swap_gb") or 0
    group = None if os.environ.get("RELAY_CROSSABLE") else (args.mem_cap_gb, swap)
    start, seen, verdict, why = time.time(), 0, "accepted", None
    for i in range(0, len(mods), 200):   # a few hundred module names to a command line
        ok, rec, out = stage([lake, "env", checker] + mods[i:i + 200], cwd=proj, timeout=left(), env=lake_env, cgroup=group)
        seen += len(mods[i:i + 200])
        if not ok:
            killed = rec["timed_out"] or rec["exit"] in (137, -9, 143, -15)
            verdict, why = ("no verdict" if killed else "refused"), rec["tail"][-400:]
            break
    result["lean_kernel"] = {"verdict": verdict, "modules": len(mods), "modules_seen": seen, "seconds": round(time.time() - start, 1), "why": why}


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

    # The compile ladder. Everything here is untrusted (the kernels check what comes out), so the cheapest
    # arrangement that produces the compiled files wins:
    #   1. the frugal front end (a long file is compiled in several fresh processes), under a memory limit;
    #   2. the same with Lean's own kernel off (debug.skipKernelTC): the compiler then only elaborates, and a
    #      computation Lean's kernel would have run inside the compiler is left to the checker. The result says so
    #      (lean_kernel_skipped): for that library there is one kernel's word, not two, until Lean's kernel is run
    #      as a pass of its own;
    #   3. stock lean (kernel off, no editor index), in case the frugal front end itself is at fault;
    #   4. the frugal front end with disk as extra memory, still under a limit (memory + disk added): past it the
    #      compile fails; it never takes the runner down.
    lake, lake_env = lean_shim(work, proj)
    frugal = os.environ.get("FRUGAL_BIN")
    with_frugal = dict(lake_env, FRUGAL_BIN=frugal, FRUGAL_MAX_MB=os.environ.get("FRUGAL_MAX_MB", "2500")) if frugal else lake_env
    without = {k: v for k, v in lake_env.items() if k != "FRUGAL_BIN"}
    result["editor_index_skipped"] = True

    def kernel_off():
        if not result.get("lean_kernel_skipped"):
            with open(os.path.join(proj, "lakefile.toml"), "a") as f:
                f.write('weakLeanArgs = ["-Ddebug.skipKernelTC=true"]\n')
            result["lean_kernel_skipped"] = True

    rungs = [("frugal" if frugal else "stock", with_frugal, False, 0), ("kernel_off", with_frugal, True, 0)]
    if frugal:
        rungs.append(("stock_lean", without, True, 0))
    rungs.append(("disk_as_memory", with_frugal, True, 1))
    ok, rec = False, {}
    for name, env_, koff, want_swap in rungs:
        if koff:
            kernel_off()
        swap = 0
        if want_swap:
            swap = add_swap(work)
            result["swap_gb"] = swap
            if not swap:
                break
        # Under relay.py the job may be frozen at any moment, and a `sudo systemd-run` in the middle of the process
        # tree is one more thing that could refuse to be frozen: there, no memory group (the relay cases so far
        # are long, not large, at the compile stage).
        group = None if os.environ.get("RELAY_CROSSABLE") else (args.mem_cap_gb, swap)
        ok, rec, _ = stage([lake, "build"], cwd=proj, timeout=left(), env=env_, cgroup=group)
        if ok or rec["timed_out"] or any("Unknown" in e for e in rec["first_errors"]):
            result["compiled_by"] = name if ok else None
            break
        result["stages"]["compile_" + name] = rec
    result["stages"]["compile"] = rec
    if not ok:
        finish("compile")

    ok, rec, out = stage(["lean", "--print-libdir"], cwd=proj)
    libdir = out.strip().splitlines()[-1]
    exports = os.path.join(work, "exports")
    # the compiled modules of every Lake dependency too (a `path` dependency builds inside its own folder)
    deps = [os.path.join(d, ".lake/build/lib/lean") for d in [os.environ.get("STRESS_STEPPER", "")] + [os.path.join(proj, ".lake/packages", p) for p in (os.listdir(os.path.join(proj, ".lake/packages")) if os.path.isdir(os.path.join(proj, ".lake/packages")) else [])] if d]
    deps = [d for d in deps if os.path.isdir(d)]
    ok, rec, out = stage(
        [sys.executable, os.path.join(os.path.dirname(HERE), "olean-export", "export_modules.py"), "--lib", os.path.join(proj, ".lake/build/lib/lean")] + [x for d in deps for x in ("--lib", d)] + ["--lib", libdir, "--root", "Stress", "--exporter", args.exporter, "--out", exports, "--jobs", "4"],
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
    if os.path.exists(os.path.join(work, "zram")):
        result["compressed_memory"] = zram_stats(work)
    if not ok:
        finish("check")

    target = ",".join(result["source"]["targets"])
    ok, rec, out = stage(py + ["join", "--work", w, "--permitted", AXIOMS, "--targets", target])
    result["stages"]["join"] = rec
    if os.path.exists(os.path.join(w, "report.json")):
        rep = json.load(open(os.path.join(w, "report.json")))
        result["stages"]["join"]["detail"] = {k: rep[k] for k in ("verdict", "reason", "names", "table_digest", "targets")}
    if ok and result.get("lean_kernel_skipped"):
        second_kernel(result, proj, lake, lake_env, args, left)
    finish(None if ok else "join")


if __name__ == "__main__":
    main()
