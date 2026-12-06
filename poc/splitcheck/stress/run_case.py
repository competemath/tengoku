#!/usr/bin/env python3
"""Take one generated library all the way: source -> compiled -> exported per module -> checked in chunks -> joined.

    run_case.py --shape S --size N --work DIR --exporter BIN [--target-nodes 1500000] [--budget-minutes 300]

Writes DIR/result.json. A case passes only if every stage finished and the join accepted the library with its
target theorem proved. Whatever happens, the result says which stage it stopped at and what each stage cost,
so a failure is as informative as a pass. Tools come from $SPLITTER, $BOOKKEEPER, $NANODA.

With --stepper-rung (or $STRESS_STEPPER_RUNG=1) the case goes through the stepper rung instead: see stepper_rung().
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import memguard  # noqa: E402
import pipeline  # noqa: E402

AXIOMS = "propext,Classical.choice,Quot.sound,sorryAx,Lean.ofReduceBool,Lean.ofReduceNat,Lean.trustCompiler"


def peak_steps(procs, step=100, keep=40):
    """[index, kind, text offset, peak MB, modules loaded] at each process whose peak differs from the last kept one of its kind by `step` MB or more
    (the first `keep` such steps); bounded however many processes ran."""
    # kept per kind of process (plan, run, other): plans and runs alternate and differ by ~200 MB by design
    out, last = [], {}
    for i, p in enumerate(procs):
        mb = p.get("peak_mb")
        if mb is None:
            continue
        kind = "plan" if "plan" in p else ("run" if "text" in p else "other")
        if kind not in last or abs(mb - last[kind]) >= step:
            out.append([i, kind, p.get("text", {}).get("from"), mb, p.get("modules_loaded")])
            last[kind] = mb
            if len(out) >= keep:
                break
    return out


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
    Under relay.py the same disk must also be able to hold the frozen job at any moment (memguard.swap_room_gb)."""
    if not sys.platform.startswith("linux"):
        return 0
    if os.environ.get("SWAP_KIND") == "zram" and not os.path.exists(os.path.join(work, "zram")):
        got = add_zram(work)
        if got:
            return got
    want_gb = int(os.environ.get("RELAY_SWAP_GB") or want_gb)
    have = memguard.meminfo()
    if have:  # what the memory guard already added counts towards the same limit
        want_gb -= have[2] // 1024
    # the disk this may take, keeping 12 GB free and, under the relay, room to freeze the job (memguard.swap_room_gb)
    where = memguard.swap_dir(work)  # under the relay: on the machine's own disk, not on the job's disk image
    gb = int(min(want_gb, memguard.swap_room_gb(where)))
    path = os.path.join(where, "swapfile")
    already = (have[2] // 1024) if have else 0
    if gb < 4 or os.path.exists(path):
        return already if already >= 4 else 0  # the disk as memory there is already counts
    cmds = [["sudo", "fallocate", "-l", f"{gb}G", path], ["sudo", "chmod", "600", path], ["sudo", "mkswap", path], ["sudo", "swapon", path]]
    return gb + already if all(subprocess.run(c, capture_output=True).returncode == 0 for c in cmds) else 0


def add_zram(work, size_gb=None):
    """Compressed memory instead of disk: pages the job is not using are kept compressed in RAM (zram), which is
    far faster than reading them back from disk and holds as many times RAM as the pages compress (a checker's
    heap of terms: several times, to be measured). `size_gb` is how much uncompressed memory it may take in; what
    it really holds must still fit in RAM. Returns size_gb, or 0 if the kernel module is not there.
    Default room: half of RAM (MEMGUARD_ZRAM_GB to change). It is tried before disk, so it must fill up while RAM
    is still left: 12-04, a 96 GB device on a 16 GB runner would never have filled, and pages would have kept
    going into it, out of RAM, instead of onto the disk added behind it. The memory guard counts none of it as
    room (memguard.ram_swap_mb)."""
    if size_gb is None:
        size_gb = int(os.environ.get("MEMGUARD_ZRAM_GB") or max(1, memguard.mem_total_mb() // 2048))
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
    # frugal/driver.py starts one fresh process after another, answers their questions under pruned imports, and
    # logs each one's peak memory to $FRUGAL_PROCS_LOG (the scaling ladder reads them: flat or not)
    driver = os.environ.get("FRUGAL_DRIVER") or os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(frugal)))), "driver.py")
    os.execv(sys.executable, [sys.executable, driver, frugal] + args)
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



def stages_seconds(stages):
    """Seconds of all stages. A ladder lists each failed rung as `<x>compile_<rung>` and its last one as `<x>compile`:
    the rung that passed, or, when every rung failed, the last failed one over again. Only that repeat is left out
    (12-05: bigproof 1e7 reported 20,448 s for 14,330 s of work; 12-06: with every `compile` left out it reported
    5,547 s, without the 15,047 s of the rung that passed)."""
    def repeat(k, v):
        return k.endswith("compile") and any(n.startswith(k + "_") and r == v for n, r in stages.items())
    return sum((v.get("seconds") or 0) for k, v in stages.items() if not repeat(k, v))

class Stages(dict):
    """A case's stage records, also written to <work>/progress.json each time one ends, so a case still running
    (under the relay: between legs) shows which stages have ended and how. 12-05: two relayed cases had lost their
    fast compile route at a thaw and went on, for legs, on the slowest fallback, and nothing outside showed it."""

    def __init__(self, work):
        super().__init__()
        self.path = os.path.join(work, "progress.json")

    def __setitem__(self, k, v):
        super().__setitem__(k, v)
        try:
            brief = {n: {x: r.get(x) for x in ("seconds", "exit", "timed_out") if isinstance(r, dict)} for n, r in self.items()}
            with open(self.path + ".tmp", "w") as f:
                json.dump({"at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "stages": brief}, f)
            os.replace(self.path + ".tmp", self.path)
        except OSError:
            pass


def stage(cmd, cwd=None, timeout=None, env=None, mem_gb=None, cgroup=None):
    """Run one stage; returns (ok, record) where record has seconds, peak memory and the end of the output.
    `mem_gb` limits address space; `cgroup=(ram_gb, swap_gb)` limits memory really used to ram_gb + swap_gb, held
    by the memory guard (memguard.py `cap_mb`). Until 12-03 that was a memory group made with `systemd-run`; the
    guard does the same from inside the job, so the limit now holds under the relay and after a thaw too, and
    every case runs the same way wherever it runs. (An address-space limit is the wrong measure for a compiler:
    stock lean failed under 14 GB of address space while using 7.7 GB, and the frugal front end maps its state
    files; the guard counts private memory only, not mapped files.)"""
    start = time.time()
    cap_mb = int((cgroup[0] + cgroup[1]) * 1024) if cgroup else None
    p = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace", env=env, start_new_session=True,
                         preexec_fn=limit_memory(mem_gb) if mem_gb else None)
    # Every stage runs beside a memory guard (memguard.py): it holds the stage to its own limit, adds disk as memory
    # while the disk can spare it, and kills the stage before the machine runs out, so a stage can fail but never
    # take the runner down.
    guard = memguard.Guard(p.pid, os.environ.get("MEMGUARD_DIR") or cwd or os.getcwd(), cap_mb=cap_mb).start()
    try:
        out, _ = p.communicate(timeout=timeout)
        timed_out = False
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, 9)
        out, _ = p.communicate()
        timed_out = True
    guarded = guard.stop()
    import resource

    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss * (1 if sys.platform == "darwin" else 1024)
    rec = {"seconds": round(time.time() - start, 1), "exit": p.returncode, "timed_out": timed_out, "peak_rss_bytes_so_far": rss, "tail": out[-600:],
           "first_errors": [line.strip()[:300] for line in out.splitlines() if "error" in line][:4]}
    if guarded["min_headroom_mb"] is not None:
        rec["memguard"] = guarded
    if guarded["killed"]:
        rec["first_errors"] = [f"memguard: stopped, {guarded.get('killed_why')}"] + rec["first_errors"][:3]
    return (p.returncode == 0 and not timed_out and not guarded["killed"]), rec, out


def frugal_summary(result, work, proj):
    """What the frugal front end's processes cost, for the scaling ladder: how many, the peak memory of the first,
    the largest and the last, and the parts a long file was written as (number, total size, largest)."""
    log = os.path.join(work, "frugal-procs.jsonl")
    procs = [json.loads(line) for line in open(log)] if os.path.exists(log) else []
    lib = os.path.join(proj, ".lake", "build", "lib", "lean")
    parts = [os.path.getsize(os.path.join(d, f)) for d, _, fs in os.walk(lib) if os.sep + "_frugal" in d for f in fs if f.endswith(".olean")]
    if procs or parts:
        # the processes that compiled (not the planning ones, which only read ahead: their peaks are given apart)
        runs = [p for p in procs if p["rc"] != 76]
        plans = [p for p in procs if p["rc"] == 76]
        peaks = [p["peak_mb"] for p in runs]
        loaded = [p["plan"]["parts"] for p in plans if "parts" in p.get("plan", {})]
        result["frugal"] = {"processes": len(procs), "peak_mb_first": peaks[0] if peaks else None,
                            "peak_mb_max": max(peaks) if peaks else None, "peak_mb_last": peaks[-1] if peaks else None,
                            "peak_mb_by_tenth": peaks[:: max(1, len(peaks) // 10)],
                            # where the peak steps (by 100 MB or more): [process index, text offset, peak MB],
                            # so a rise can be placed in the file without keeping every process's line
                            "peak_steps": peak_steps(procs),
                            "plans": len(plans), "plan_peak_mb_max": max((p["peak_mb"] for p in plans), default=None),
                            "parts_loaded_max": max(loaded, default=None),
                            "full_loads": sum(1 for p in plans if p.get("plan", {}).get("load") == "all"),
                            "fallback_all": sum(1 for p in procs if p.get("fallback") == "all"),
                            "fallback_whole": sum(1 for p in procs if p.get("fallback") == "whole"),
                            "clashes": sum(p.get("commit", {}).get("clashes", 0) for p in procs),
                            "cursor_kb_max": max((p.get("cursor_kb", 0) for p in procs), default=None),
                            "modules_loaded_max": max((p.get("modules_loaded", 0) for p in procs), default=None),
                            "modules_loaded_by_tenth": [p["modules_loaded"] for p in [q for q in runs if "modules_loaded" in q][:: max(1, len([q for q in runs if "modules_loaded" in q]) // 10)]],
                            "scheduler": result.get("scheduler"),
                            "sliced_max": max((p.get("sliced", 0) for p in procs), default=None),
                            "files": sum(1 for p in procs if "module" in p),
                            "parts": len(parts), "parts_mb": round(sum(parts) / 2**20, 1), "largest_part_mb": round(max(parts) / 2**20, 1) if parts else 0,
                            # what writing each part cost (driver.py `write`): [process, its peak, held at start, held
                            # before the write, peak before and after the write, file] in MB, and the pieces it made; the first 40
                            "writes": [[i, p["peak_mb"]] + list(p["write"].values()) for i, p in enumerate(procs) if "write" in p][:40]}


def build_command(proj, work, lake, env_, result):
    """How the project is compiled: with the frugal front end and no package required, by the cannon's own scheduler
    (frugal/schedule.py: each module given only its own file, so a long chain of files costs its length, not its
    square as under Lake, which hands every module the list of all modules below it); otherwise `lake build`.
    STRESS_SCHEDULER=lake forces Lake."""
    frugal = env_.get("FRUGAL_BIN")
    lakefile = open(os.path.join(proj, "lakefile.toml"), encoding="utf-8").read()
    if not frugal or os.environ.get("STRESS_SCHEDULER") == "lake" or re.search(r"^\s*\[\[require\]\]", lakefile, re.M):
        result["scheduler"] = "lake"
        return [lake, "build"]
    result["scheduler"] = "own"
    here = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(frugal))))
    roots = re.findall(r'^\s*defaultTargets\s*=\s*\[([^\]]*)\]', lakefile, re.M)
    roots = [r.strip().strip('"') for r in roots[0].split(",") if r.strip()] if roots else ["Stress"]
    cmd = [sys.executable, os.path.join(here, "schedule.py"), "--src", proj, "--lib", os.path.join(proj, ".lake", "build", "lib", "lean"),
           "--jobs", str(os.cpu_count() or 4), "--work", work]
    for r in roots:
        cmd += ["--root", r]
    if result.get("lean_kernel_skipped"):
        cmd += ["--lean-arg=-Ddebug.skipKernelTC=true"]  # (`=`: a value that starts with "-" is not an option)
    return cmd + ["--", sys.executable, os.path.join(here, "driver.py"), frugal]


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
    group = (args.mem_cap_gb, swap)
    start, seen, verdict, why = time.time(), 0, "accepted", None
    for i in range(0, len(mods), 200):   # a few hundred module names to a command line
        ok, rec, out = stage([lake, "env", checker] + mods[i:i + 200], cwd=proj, timeout=left(), env=lake_env, cgroup=group)
        seen += len(mods[i:i + 200])
        if not ok:
            killed = rec["timed_out"] or rec["exit"] in (137, -9, 143, -15)
            verdict, why = ("no verdict" if killed else "refused"), rec["tail"][-400:]
            break
    result["lean_kernel"] = {"verdict": verdict, "modules": len(mods), "modules_seen": seen, "seconds": round(time.time() - start, 1), "why": why}


# ---------------------------------------------------------------------------------------------- the stepper rung
#
# The stepper (stepper/, untrusted) cuts a proof by one long kernel computation (`decide +kernel`) into many small
# theorems with the same statement, but only in a module that says `import Stepper` + `set_option stepper.enable
# true`. A stepped copy is not the source as given, so it counts for the case only if the trusted bookkeeper shows
# that the copy proves the original's statements:
#   1. challenge: the ORIGINAL source, compiled with Lean's kernel off (nothing from it is trusted), exported,
#      fingerprinted chunk by chunk WITHOUT any checker (`bookkeeper receipt` with no --nanoda) and joined with
#      `bookkeeper join --no-kernel`: a table of what the original declares and states;
#   2. solution: a copy with the two lines added to every module containing `decide +kernel` and the stepper as a
#      Lake dependency, taken through the normal path (compile ladder, export, the unmodified checker on every
#      chunk, join with kernel acceptance required);
#      with STRESS_STEPPER_MODE=emit the copy is made for the streaming stepper instead (the theorem's module cut
#      in two, the parts written by a generator run before the compile ladder): see the block above
#      STEP_SUFFIX_TAIL. Everything else of the rung is the same;
#   3. stepper library: a tiny project whose one module is `import Stepper`, through the same normal path (the
#      unmodified checker on every chunk, join with kernel acceptance required): a kernel-checked table of the
#      stepper and everything it imports;
#   4. `bookkeeper compare --challenge <1> --solution <2>`: every constant of the original that the copy has is
#      identical, and each target is a proven theorem with the original's statement. Table 1 was made without a
#      checker, so its join (`--no-kernel`) refuses it unless it is closed: every name any declaration refers to
#      is declared in it (the bookkeeper's reference check). With both tables closed, everything a target's
#      statement reaches is the original's own constant, unchanged; whatever else the copy declares (stepper
#      pieces, equation lemmas and helpers Lean makes on demand) cannot change what the statement means.
#      (Until 12-03 14:37 the rung used `--solution-closed-over-challenge` instead; it refused Lean's on-demand
#      helper `spin.match_1.splitter`, a definition. Table 3 is still built and checked, but no longer used.)
# The case passes only if the solution's and the stepper library's joins accepted (unmodified checker), the
# challenge's join accepted with its reference check, and the compare accepted. The challenge side alone never
# passes anything.
#
# WHEN it runs: only when asked (--stepper-rung, or $STRESS_STEPPER_RUNG=1 from run.json `stress.stepper_rung`),
# and then INSTEAD of the normal path, not as a fallback after it: the cases it is for (spin 10000000, compute 24)
# are those whose plain check runs for many hours, so letting the normal path fail first would spend the budget.
# Without the option nothing below runs and the normal path is exactly as it was.

STEPPER_LINES = ("import Stepper", "set_option stepper.enable true")  # the two lines gen.py's *step shapes add
STEP_MARK = "decide +kernel"
_HEADER_LINE = re.compile(r"^(prelude|module|((public|private)\s+)?(meta\s+)?import\s.*)$")


def rung_wanted(args):
    return bool(args.stepper_rung) or os.environ.get("STRESS_STEPPER_RUNG", "").strip().lower() in ("1", "true", "yes")


def header_end(text):
    """Offset just past the last line of a Lean file's header (`module`, `prelude`, `import ...`), skipping blank
    lines and comments before it; 0 if there is none. An option may only be set after the last import."""
    end = pos = depth = 0
    for line in text.splitlines(keepends=True):
        s = line.strip()
        if depth or (s.startswith("/-") and not s.startswith(("/-!", "/--"))):
            depth = max(0, depth + s.count("/-") - s.count("-/"))  # a block comment, possibly nested
        elif not s or s.startswith("--"):
            pass
        elif _HEADER_LINE.match(s):
            end = pos + len(line)
        else:
            break  # the first command: the header is over
        pos += len(line)
    return end


def step_module_text(text):
    """The module with the stepper switched on (the two lines right after its header), or None if it has nothing
    to step (no `decide +kernel`) or already imports the stepper."""
    if STEP_MARK not in text or re.search(r"^\s*import\s+Stepper\s*$", text, re.M):
        return None
    at = header_end(text)
    sep = "\n" if at and not text[:at].endswith("\n") else ""
    return text[:at] + sep + "".join(line + "\n" for line in STEPPER_LINES) + text[at:]


def stepper_require(stepper_path):
    """The Lake dependency block gen.py writes for the *step shapes (json.dumps gives the same quoted path for any
    ordinary path, and a valid TOML string for an unusual one)."""
    return f"\n[[require]]\nname = \"stepper\"\npath = {json.dumps(stepper_path)}\n"


def add_stepper_require(lakefile, stepper_path):
    """lakefile.toml text with the stepper required. The block goes before the first table, not at the end: the
    compile ladder's kernel_off rung appends `weakLeanArgs = [...]` to the end of the file, which must land in
    `[[lean_lib]]`, not in `[[require]]`."""
    if re.search(r'^\s*name\s*=\s*"stepper"\s*$', lakefile, re.M):
        raise ValueError("the lakefile already requires the stepper")
    block = stepper_require(stepper_path)
    m = re.search(r"^\s*\[", lakefile, re.M)
    if not m:
        return lakefile + ("" if lakefile.endswith("\n") else "\n") + block
    return lakefile[: m.start()].rstrip("\n") + "\n" + block + "\n" + lakefile[m.start():].lstrip("\n")


def tree_sha256(proj):
    """sha256 of a project's files as gen.py computes source_sha256 (path, NUL, text, NUL, in path order),
    build folders left out."""
    files = []
    for d, dirs, fs in os.walk(proj):
        dirs[:] = [x for x in dirs if x != ".lake"]
        files += [os.path.relpath(os.path.join(d, f), proj).replace(os.sep, "/") for f in fs]
    tree = hashlib.sha256()
    for rel in sorted(files):
        tree.update(rel.encode() + b"\0" + open(os.path.join(proj, rel), "rb").read() + b"\0")
    return tree.hexdigest()


def make_stepped_copy(src, dst, stepper_path, mode="v1"):
    """Copy the project's source (no build folder) and switch the stepper on in it: the two lines in every module
    that contains `decide +kernel`, the stepper as a Lake dependency. A plain text edit, whatever the shape.
    mode "emit" (STRESS_STEPPER_MODE=emit): the streaming stepper instead, see make_emit_copy()."""
    if mode == "emit":
        return make_emit_copy(src, dst, stepper_path)
    shutil.copytree(src, dst, ignore=shutil.ignore_patterns(".lake"))
    edited = []
    for d, dirs, fs in os.walk(dst):
        for f in sorted(fs):
            if not f.endswith(".lean"):
                continue
            p = os.path.join(d, f)
            with open(p, encoding="utf-8", newline="") as h:
                new = step_module_text(h.read())
            if new is not None:
                with open(p, "w", encoding="utf-8", newline="") as h:
                    h.write(new)
                edited.append(os.path.relpath(p, dst).replace(os.sep, "/"))
    lf = os.path.join(dst, "lakefile.toml")
    with open(lf, encoding="utf-8", newline="") as h:
        text = add_stepper_require(h.read(), stepper_path)
    with open(lf, "w", encoding="utf-8", newline="") as h:
        h.write(text)
    return {"modules_edited": sorted(edited), "source_sha256": tree_sha256(dst)}


# ------------------------------------------------------------------ the stepper rung, streaming mode (v2, `step_emit`)
#
# Selected by STRESS_STEPPER_MODE=emit; without it the rung is exactly as above (v1: the stepper runs inside the
# compile of the theorem's module and holds every piece, about 2.5 KB per step).
#
# v2 writes the pieces to part files while it evaluates (stepper/README.md, section 9). For each theorem
# `T : stmt := by decide +kernel` in module M of the copy:
#   M                 keeps everything before T (its prefix), with the scopes still open at that point closed;
#   M_StepParts/P<k>  the parts, written by the generator (each imports StepLoad, M and the part before);
#   M_StepParts       imports the last part, which declares `T._stepped : stmt`;
#   M_StepTail        imports M and M_StepParts, reopens the namespaces/sections/`open`s in force at T, and holds
#                     `theorem T : stmt := _root_.T._stepped` (same modifiers and `set_option ... in` lines) and
#                     everything that came after T in M;
#   every module that imported M also imports M_StepTail, so whatever used T still finds it.
# Build order on the solution side: `lake build +M` (and the stepper's dynlibs), then the generator
# (`lake env lean Gen.lean`, Gen = `import Stepper` + `import M` + `step_emit T "<copy>" M_StepParts : stmt` in the
# same scopes), then the normal compile ladder builds parts, tail and the rest. T keeps its name and statement, so
# the challenge, the joins and the compare are unchanged. The generator is untrusted: what counts is the kernel's
# check of the parts when they are compiled and, after that, the unmodified checker.

STEP_SUFFIX_TAIL, STEP_SUFFIX_PARTS = "_StepTail", "_StepParts"
_SCOPE_OPEN = re.compile(r"^(?:(?:noncomputable|public|private)\s+)*(namespace|section)\b\s*(\S*)\s*$")
_SCOPE_END = re.compile(r"^end\b\s*(\S*)\s*$")
_SCOPED_LINE = re.compile(r"^(open\s.*|set_option\s+\S+\s+\S+|variable\b.*|universe\b.*)$")  # in force until `end`
_ATTACHED = re.compile(r"^(set_option\s+\S+\s+\S+\s+in|@\[.*\])$")  # lines that belong to the command below them
_THEOREM = re.compile(r"^((?:(?:protected|nonrec)\s+)*theorem\s+)([^\s:({\[⦃]+)")
_LOCAL_SYNTAX = re.compile(r"^(?:@\[[^\]]*\]\s*)?(local|scoped)\s|^attribute\s+\[\s*(local|scoped)\b", re.M)


def stepper_mode():
    # v2 ("emit", streaming, flat memory) is the default since it passed compute 24 (12-03 17:05), where v1 ran its
    # runner out of memory; v1 only when asked for by name
    return "v1" if os.environ.get("STRESS_STEPPER_MODE", "").strip().lower() == "v1" else "emit"


def _code_lines(text):
    """The lines of a Lean file with a flag: False for a line inside (or opening) a block comment."""
    depth, out = 0, []
    for line in text.splitlines(keepends=True):
        s = line.strip()
        if depth or (s.startswith("/-")):
            depth = max(0, depth + s.count("/-") - s.count("-/"))
            out.append((line, False))
        else:
            out.append((line, True))
    return out


def _depth0_find(s, token, start=0):
    """Index of `token` in s at bracket depth 0 (outside strings and line comments), or -1."""
    depth, i, n = 0, start, len(s)
    while i < n:
        c = s[i]
        if c == '"':
            i += 1
            while i < n and s[i] != '"':
                i += 2 if s[i] == "\\" else 1
        elif s.startswith("--", i):
            while i < n and s[i] != "\n":
                i += 1
            continue
        elif c in "([{⟨⦃":
            depth += 1
        elif c in ")]}⟩⦄":
            depth -= 1
        elif depth == 0 and s.startswith(token, i):
            return i
        i += 1
    return -1


def lean_str(s):
    """A Lean string literal for s."""
    if any(ord(c) < 32 for c in s):
        raise ValueError(f"a path with a control character: {s!r}")
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def split_for_emit(text, module):
    """Find the theorem proved by `decide +kernel` in a module's text and cut the module there.
    Returns None if the module has no `decide +kernel`; raises ValueError for anything this cannot do safely.
    Otherwise a dict: prefix_text (M), tail_body (M_StepTail after its imports), context (the lines to reopen the
    scopes at the theorem), attached (the `set_option ... in` lines on the theorem), theorem (full name),
    statement (its text)."""
    if STEP_MARK not in text:
        return None
    if re.search(r"^\s*(module|prelude)\b", text[: header_end(text)], re.M):
        raise ValueError(f"{module}: a `module`/`prelude` header is not supported")
    lines = _code_lines(text)
    starts = [i for i, (line, code) in enumerate(lines) if code and _THEOREM.match(line) and not line[0].isspace()]
    found = []
    for i in starts:
        j = i + 1  # the command goes on while lines are blank or indented
        while j < len(lines) and (not lines[j][0].strip() or lines[j][0][0].isspace()):
            j += 1
        while j > i + 1 and not lines[j - 1][0].strip():
            j -= 1
        cmd = "".join(line for line, _ in lines[i:j])
        if STEP_MARK in cmd:
            found.append((i, j, cmd))
    if len(found) != 1:
        raise ValueError(f"{module}: {len(found)} theorems proved by `{STEP_MARK}` found; exactly one per module is supported")
    i, j, cmd = found[0]
    if text.count(STEP_MARK) != cmd.count(STEP_MARK):
        raise ValueError(f"{module}: `{STEP_MARK}` also appears outside the theorem")
    m = _THEOREM.match(cmd)
    name, after = m.group(2), cmd[m.end():]
    if not after.lstrip().startswith(":"):
        raise ValueError(f"{module}: theorem {name} has binders or an unusual form; only `theorem T : stmt := by {STEP_MARK}`")
    colon = m.end() + after.index(":")
    assign = _depth0_find(cmd, ":=", colon + 1)
    if assign < 0 or not re.fullmatch(r"by\s+decide\s+\+kernel\s*", cmd[assign + 2:].strip() + " "):
        raise ValueError(f"{module}: theorem {name}: the proof is not exactly `by {STEP_MARK}`")
    statement = cmd[colon + 1: assign].strip()
    if not statement:
        raise ValueError(f"{module}: theorem {name}: empty statement")
    # the lines that belong to the theorem from above: `set_option ... in`, attributes, a doc comment
    a = i
    while a > 0:
        prev = lines[a - 1][0].strip()
        if lines[a - 1][1] and _ATTACHED.match(prev):
            a -= 1
        elif not lines[a - 1][1] and prev.endswith("-/"):  # the end of a block comment: a doc comment is kept with T
            k = a - 1
            while k > 0 and not lines[k][0].lstrip().startswith("/-"):
                k -= 1
            if not lines[k][0].lstrip().startswith("/--"):
                break
            a = k
        else:
            break
    # the scopes in force at line a: namespace/section stack, and the lines that hold until their `end`
    before = "".join(line for line, _ in lines[:a])
    if _LOCAL_SYNTAX.search(before):
        raise ValueError(f"{module}: local or scoped notation/attributes before the theorem cannot be carried to the tail")
    ctx, ns = [], []  # ctx: (kind, line); ns: namespace components of each open scope
    for line, code in lines[header_end_lines(lines, text):a]:
        s = line.split("--")[0].strip() if code else ""
        if not s:
            continue
        mo, me = _SCOPE_OPEN.match(s), _SCOPE_END.match(s)
        if mo:
            ctx.append(("scope", s))
            ns.append(mo.group(2).split(".") if mo.group(1) == "namespace" and mo.group(2) else [])
        elif me:
            while ctx and ctx[-1][0] != "scope":
                ctx.pop()
            if not ctx:
                raise ValueError(f"{module}: an `end` without an open scope")
            ctx.pop()
            ns.pop()
        elif _SCOPED_LINE.match(s) and not s.endswith(" in"):
            ctx.append(("line", s))
    full = name[len("_root_."):] if name.startswith("_root_.") else ".".join([c for comp in ns for c in comp] + [name])
    if any(c in full for c in "«»"):
        raise ValueError(f"{module}: a theorem name with «» is not supported")
    context = [s for _, s in ctx]
    attached = [lines[k][0].strip() for k in range(a, i) if lines[k][1] and lines[k][0].strip().startswith("set_option")]
    closing = [("end " + _SCOPE_OPEN.match(s).group(2)).rstrip() for kind, s in reversed(ctx) if kind == "scope"]
    prefix = before.rstrip("\n") + "\n" + "".join(c + "\n" for c in closing)
    attached_text = "".join(line for line, _ in lines[a:i])
    new_cmd = cmd[:assign].rstrip() + " :=\n  _root_." + full + "._stepped\n"
    rest = "".join(line for line, _ in lines[j:])
    tail_body = "".join(c + "\n" for c in context) + attached_text + new_cmd + rest
    return {"prefix_text": prefix, "tail_body": tail_body, "context": context, "attached": attached, "theorem": full, "statement": statement}


def header_end_lines(lines, text):
    """header_end() as a line count."""
    end, pos = header_end(text), 0
    for k, (line, _) in enumerate(lines):
        if pos >= end:
            return k
        pos += len(line)
    return len(lines)


def make_emit_copy(src, dst, stepper_path):
    """The copy for the streaming stepper: each module with a theorem proved by `decide +kernel` cut in two (see the
    comment above STEP_SUFFIX_TAIL), its importers also importing the tail, the stepper as a Lake dependency. The
    parts themselves are written later, by emit_parts(), once the prefix module is compiled."""
    if re.search(r"^\s*srcDir\s*=", open(os.path.join(src, "lakefile.toml"), encoding="utf-8").read(), re.M):
        raise ValueError("a lakefile with srcDir is not supported by the emit mode")
    shutil.copytree(src, dst, ignore=shutil.ignore_patterns(".lake"))
    files = {}
    for d, dirs, fs in os.walk(dst):
        for f in fs:
            if f.endswith(".lean"):
                rel = os.path.relpath(os.path.join(d, f), dst)
                files[rel[: -len(".lean")].replace(os.sep, ".")] = os.path.join(d, f)
    plan = []
    for mod in sorted(files):
        with open(files[mod], encoding="utf-8", newline="") as h:
            text = h.read()
        cut = split_for_emit(text, mod)
        if cut is None:
            continue
        tail, parts = mod + STEP_SUFFIX_TAIL, mod + STEP_SUFFIX_PARTS
        tail_path = os.path.join(dst, *tail.split(".")) + ".lean"
        parts_path = os.path.join(dst, *parts.split("."))
        if tail in files or parts in files or os.path.exists(tail_path) or os.path.exists(parts_path) or os.path.exists(parts_path + ".lean"):
            raise ValueError(f"{mod}: the names {tail} / {parts} are taken")
        with open(files[mod], "w", encoding="utf-8", newline="") as h:
            h.write(cut["prefix_text"])
        with open(tail_path, "w", encoding="utf-8", newline="") as h:
            h.write(f"import {mod}\nimport {parts}\n" + cut["tail_body"])
        plan.append(dict(module=mod, tail_module=tail, parts_module=parts, theorem=cut["theorem"], statement=cut["statement"],
                         context=cut["context"], attached=cut["attached"], importers=[]))
    if not plan:
        raise ValueError(f"no theorem proved by `{STEP_MARK}` found")
    for p in plan:  # whatever imported M also imports the tail
        imp = re.compile(r"^([ \t]*(?:(?:public|private)\s+)?(?:meta\s+)?import\s+" + re.escape(p["module"]) + r"[ \t]*)$", re.M)
        for mod, path in files.items():
            if mod == p["module"]:
                continue
            with open(path, encoding="utf-8", newline="") as h:
                text = h.read()
            at = header_end(text)
            new_head, n = imp.subn(lambda mo: mo.group(1) + "\nimport " + p["tail_module"], text[:at])
            if n:
                with open(path, "w", encoding="utf-8", newline="") as h:
                    h.write(new_head + text[at:])
                p["importers"].append(mod)
        if not p["importers"]:
            raise ValueError(f"no module imports {p['module']}, so its tail would not be built")
    lf = os.path.join(dst, "lakefile.toml")
    with open(lf, encoding="utf-8", newline="") as h:
        text = add_stepper_require(h.read(), stepper_path)
    with open(lf, "w", encoding="utf-8", newline="") as h:
        h.write(text)
    edited = sorted({p["module"] for p in plan} | {m for p in plan for m in p["importers"]})
    return {"mode": "emit", "modules_edited": edited, "modules_added": sorted(p["tail_module"] for p in plan),
            "emit": plan, "source_sha256": tree_sha256(dst)}


def gen_options():
    """Extra stepper options for the generator from $STRESS_STEPPER_EMIT_OPTIONS, e.g. "stepper.partBytes=20000"
    (space-separated name=value; a name stepper.<word>, a value a number or true/false)."""
    out = []
    for kv in os.environ.get("STRESS_STEPPER_EMIT_OPTIONS", "").split():
        m = re.fullmatch(r"(stepper\.[A-Za-z]+)=(\d+|true|false)", kv)
        if not m:
            raise ValueError(f"STRESS_STEPPER_EMIT_OPTIONS: cannot use {kv!r}")
        out.append(f"set_option {m.group(1)} {m.group(2)}\n")
    return "".join(out)


def gen_text(p, copy_dir, stats):
    """The generator file for one theorem: the prefix module, the same scopes, `step_emit`."""
    return ("import Stepper\nimport " + p["module"] + "\n" + f"set_option stepper.stats {lean_str(stats)}\n" + gen_options()
            + "".join(c + "\n" for c in p["context"]) + "".join(s + "\n" for s in p["attached"])
            + f"step_emit {p['theorem']} {lean_str(copy_dir)} {p['parts_module']} :\n    " + p["statement"].replace("\n", "\n    ") + "\n")


PEAK_WRAPPER = """import resource, subprocess, sys
rc = subprocess.call(sys.argv[1:])
r = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
print("STEPGEN_PEAK_RSS_BYTES=%d" % (r if sys.platform == "darwin" else r * 1024))
sys.exit(rc if rc >= 0 else 128 - rc)
"""


def emit_parts(result, proj, work, args, left, plan, stepper):
    """Solution side, streaming mode, before the compile ladder: compile the prefix modules (and the stepper's
    dynlibs), then run the generator once per theorem; it writes the parts into the copy's source tree. Stages
    `solution_prefix_build` and `solution_generate` (seconds, the generator's own peak memory, parts and their
    bytes). Returns the stage it stopped at, or None."""
    st = result["stages"]
    lake, lake_env = lean_shim(work, proj)
    env_ = {k: v for k, v in lake_env.items() if k != "FRUGAL_BIN"}  # small modules: stock lean, kernel on
    group = (args.mem_cap_gb, 0)
    ok, rec, _ = stage([lake, "build", "+StepLoad:dynlib", "+Stepper:dynlib"] + ["+" + p["module"] for p in plan], cwd=proj, timeout=left(), env=env_, cgroup=group)
    st["solution_prefix_build"] = rec
    if not ok:
        return "solution_prefix_build"
    gen = {"seconds": 0.0, "exit": 0, "timed_out": False, "peak_rss_bytes": 0, "parts": 0, "part_bytes": 0, "per_theorem": []}
    st["solution_generate"] = gen
    libdir = os.path.join(stepper, ".lake", "build", "lib", "lean")
    dyn = []
    for m in ("StepLoad", "Stepper"):
        hits = sorted(f for f in (os.listdir(libdir) if os.path.isdir(libdir) else []) if re.fullmatch(rf"(lib)?stepper_{m}\.(so|dylib|dll)", f))
        if not hits:
            gen["error"] = f"no compiled dynlib of {m} in {libdir}"
            return "solution_generate"
        dyn.append("--load-dynlib=" + os.path.join(libdir, hits[0]))
    lean = os.path.join(os.path.dirname(lake), "lean")
    gdir = os.path.join(work, "stepgen")
    os.makedirs(gdir, exist_ok=True)
    for i, p in enumerate(plan):
        gfile, stats = os.path.join(gdir, f"Gen{i}.lean"), os.path.join(gdir, f"stats{i}.jsonl")
        if os.path.exists(stats):
            os.remove(stats)
        try:
            text = gen_text(p, os.path.abspath(proj), stats)
        except ValueError as e:
            gen["error"] = str(e)
            return "solution_generate"
        with open(gfile, "w", encoding="utf-8") as h:
            h.write(text)
        ok, rec, out = stage([sys.executable, "-c", PEAK_WRAPPER, lake, "env", lean] + dyn + [gfile], cwd=proj, timeout=left(), env=env_, cgroup=group)
        peak = [int(x) for x in re.findall(r"^STEPGEN_PEAK_RSS_BYTES=(\d+)$", out, re.M)]
        line = None
        try:
            rows = [json.loads(x) for x in open(stats) if x.startswith('{"decl"')]
            line = rows[-1] if rows else None
        except (OSError, ValueError):
            pass
        pdir = os.path.join(proj, *p["parts_module"].split("."))
        files = [f for f in (os.listdir(pdir) if os.path.isdir(pdir) else []) if re.fullmatch(r"P\d+\.lean", f)]
        nbytes = sum(os.path.getsize(os.path.join(pdir, f)) for f in files)
        refused = "no pieces were written" in out
        row = {"theorem": p["theorem"], "seconds": rec["seconds"], "exit": rec["exit"], "timed_out": rec["timed_out"], "peak_rss_bytes": peak[-1] if peak else None,
               "parts": len(files), "part_bytes": nbytes, "refused": refused, "stats": line}
        gen["per_theorem"].append(row)
        gen["seconds"] = round(gen["seconds"] + rec["seconds"], 1)
        gen["peak_rss_bytes"] = max(gen["peak_rss_bytes"], row["peak_rss_bytes"] or 0)
        gen["parts"] += len(files)
        gen["part_bytes"] += nbytes
        gen["exit"], gen["timed_out"] = rec["exit"], rec["timed_out"]
        if not ok or refused or not files or not line:
            gen.update(tail=rec["tail"], first_errors=rec["first_errors"],
                       error=f"{p['theorem']}: " + ("the stepper refused" if refused else "the generator failed" if not ok else "no parts were written"))
            return "solution_generate"
    return None


STEPPER_LIB_LAKEFILE = 'name = "stepperlib"\ndefaultTargets = ["Stress"]\n\n[[lean_lib]]\nname = "Stress"\n'


def make_stepper_lib_project(dst, toolchain, stepper_path):
    """A project with one module, `Stress` = `import Stepper`, and the stepper as a Lake dependency: checked
    like the solution, it gives the kernel-checked table of the stepper library and all it imports (the
    allow table of the strict compare). Named `Stress` because check_side exports the root `Stress`."""
    os.makedirs(dst)
    files = {"lean-toolchain": toolchain, "lakefile.toml": add_stepper_require(STEPPER_LIB_LAKEFILE, stepper_path), "Stress.lean": "import Stepper\n"}
    for name, text in files.items():
        with open(os.path.join(dst, name), "w", encoding="utf-8", newline="") as h:
            h.write(text)


DECL_START = re.compile(rb"^(?:@\[|private |protected |noncomputable |theorem |lemma |def |abbrev |example |instance |structure |class |inductive |opaque |axiom |namespace |section |end |open |variable |set_option |#)")


def largest_command_bytes(proj):
    """About the size of the largest single command of the project's own Lean files: the longest stretch between two
    lines that start a top-level command. Read in 8 MB blocks, so a file of any size costs no more memory."""
    best = 0
    for d, dirs, fs in os.walk(proj):
        dirs[:] = [x for x in dirs if x != ".lake"]
        for f in fs:
            if not f.endswith(".lean"):
                continue
            last, pos, tail = 0, 0, b""
            with open(os.path.join(d, f), "rb") as h:
                while True:
                    block = h.read(8 << 20)
                    if not block:
                        break
                    text = tail + block
                    lines = text.split(b"\n")
                    tail = lines.pop()
                    for line in lines:
                        if DECL_START.match(line):
                            best = max(best, pos - last)
                            last = pos
                        pos += len(line) + 1
            best = max(best, pos + len(tail) - last)
    return best


def project_db(work, proj):
    """The frugal project index of one project: one per project folder, never shared between projects. 12-06: the
    stepper rung compiles the original (lib) and the stepped copy (lib-stepped) in the same work folder, both with a
    module `Stress.Compute`; with one shared index the copy's build looked up the original's parts and stopped at
    `p000001.olean ... does not exist` (compute 22), and it could as well have loaded another project's constants."""
    return os.path.join(work, "frugal-project-" + os.path.basename(os.path.normpath(proj)) + ".sqlite")


def ladder_rungs(result, key, proj, with_frugal, without, frugal):
    """The compile ladder's rungs, (name, env, kernel_off, want_swap), for both ladders: main()'s and the stepper
    rung's compile_ladder(). One list, so the two cannot drift apart (12-06: the chain rung was added to the stepper
    rung's ladder only, and a board-form `bigproof 1e7` never reached it).

    The chain rung (12-06): a single command too large for one process (`bigproof 1e7`: the frugal rung was stopped
    at its 12 GB cap after 2 h). The theorem is compiled by a chain of processes, each stopping after a finished
    piece while it and the write of what it made fit under FRUGAL_MAX_MB (Frugal.lean "A command split across
    processes", FRUGAL_WRITE_FACTOR), with a large proposition in its statement kept as named pieces
    (FRUGAL_STMT_BYTES). Measured as a case variant on bigproof 1e6, 3e6 and 1e7 before it became a rung. Only after
    the frugal rung failed, and only for a project with a command of FRUGAL_CHAIN_MIN_BYTES (1 MB) or more, so a case
    that passes on the frugal rung never sees it, and a project of many small commands never waits for it."""
    rungs = [("frugal" if frugal else "stock", with_frugal, False, 0)]
    big = largest_command_bytes(proj) if frugal else 0
    result.setdefault("largest_command_bytes", {})[key] = big
    if frugal and big >= int(os.environ.get("FRUGAL_CHAIN_MIN_BYTES", str(1 << 20))):
        chain = dict(with_frugal, FRUGAL_PRUNE="0", FRUGAL_SPLIT="1", FRUGAL_STMT_BYTES=os.environ.get("FRUGAL_STMT_BYTES") or "2000")
        rungs.append(("frugal_chain", chain, False, 0))
    rungs.append(("kernel_off", with_frugal, True, 0))
    if frugal:
        rungs.append(("stock_lean", without, True, 0))
    rungs.append(("disk_as_memory", with_frugal, True, 1))
    return rungs


def fresh_start_for(name, proj, work):
    """Before the chain rung: the failed rung's compiled files and state links are another mode's (pruned windows),
    so they are removed, with its process log and project index kept under another name."""
    if name != "frugal_chain":
        return
    shutil.rmtree(os.path.join(proj, ".lake", "build"), ignore_errors=True)
    for x in (project_db(work, proj), os.path.join(work, "frugal-procs.jsonl")):
        if os.path.exists(x):
            os.replace(x, x + ".before-chain")


def compile_ladder(result, side, proj, work, args, left, kernel_always_off=False):
    """main()'s compile ladder for one project of the rung (stages `<side>_compile[_<rung>]`). With
    kernel_always_off only the rungs with Lean's kernel off are tried (the challenge: its compile is never
    trusted, only its statements are compared). Returns (ok, compiled_by, lean_kernel_skipped, lake, lake_env)."""
    lake, lake_env = lean_shim(work, proj)
    frugal = os.environ.get("FRUGAL_BIN")
    # FRUGAL_ROLL: a long file is written as a chain of small compiled modules as it goes (DESIGN-cannon.md 2.1);
    # FRUGAL_PRUNE: each process reads only its stretch of the text and loads only the parts it names (2.2)
    with_frugal = dict(lake_env, FRUGAL_BIN=frugal, FRUGAL_MAX_MB=os.environ.get("FRUGAL_MAX_MB", "2500"),
                       FRUGAL_ROLL=os.environ.get("FRUGAL_ROLL", "1"), FRUGAL_PRUNE=os.environ.get("FRUGAL_PRUNE", "1"),
                       FRUGAL_WINDOW=os.environ.get("FRUGAL_WINDOW", "20000"),
                       # one index for the whole project: a file loads copies of the earlier files' constants it names,
                       # not everything below it (sliced imports, DESIGN-cannon.md 2.3)
                       FRUGAL_PROJECT_DB=project_db(work, proj),
                       FRUGAL_PROCS_LOG=os.path.join(work, "frugal-procs.jsonl")) if frugal else lake_env
    without = {k: v for k, v in lake_env.items() if k != "FRUGAL_BIN"}
    rungs = ladder_rungs(result, side, proj, with_frugal, without, frugal)
    if kernel_always_off:
        rungs = [r for r in rungs if r[2]]
    skipped, ok, rec, compiled_by = False, False, {}, None
    for name, env_, koff, want_swap in rungs:
        if koff and not skipped:
            with open(os.path.join(proj, "lakefile.toml"), "a") as f:
                f.write('weakLeanArgs = ["-Ddebug.skipKernelTC=true"]\n')
            skipped = True
        swap = 0
        if want_swap:
            swap = result.get("swap_gb") or add_swap(work)  # a second add_swap would find the swap file and add nothing
            result["swap_gb"] = swap
            if not swap:
                break
        fresh_start_for(name, proj, work)
        group = (args.mem_cap_gb, swap)
        ok, rec, _ = stage([lake, "build"], cwd=proj, timeout=left(), env=env_, cgroup=group)
        if ok or rec["timed_out"] or any("Unknown" in e for e in rec["first_errors"]):
            compiled_by = name if ok else None
            break
        result["stages"][f"{side}_compile_{name}"] = rec
    result["stages"][f"{side}_compile"] = rec
    return ok, compiled_by, skipped, lake, lake_env


def check_detail(w):
    """What the chunks stage did, as main() records it."""
    rows = [json.loads(line) for line in open(os.path.join(w, "chunks-all.jsonl"))] if os.path.exists(os.path.join(w, "chunks-all.jsonl")) else []
    plan = json.load(open(os.path.join(w, "plan.json")))["chunks"] if os.path.exists(os.path.join(w, "plan.json")) else []
    kernel = [(t.get("receipt") or {}).get("kernel") or {} for r in rows for t in r["tries"]]
    return {
        "chunks": len(plan),
        "chunks_accepted": sum(1 for r in rows if r["ok"]),
        "tries": sum(len(r["tries"]) for r in rows),
        "pieces": sum(len(r.get("pieces") or []) for r in rows),
        "endings": {e: sum(1 for r in rows for t in r["tries"] if t.get("ended") == e) for e in ("accepted", "refused", "stack", "memory")},
        "kernel_peak_rss_bytes": max([k.get("peak_rss_bytes", 0) for k in kernel] or [0]),
        "chunk_bytes": sum((r["tries"][-1].get("emit") or {}).get("bytes", 0) for r in rows if r["tries"]),
        # the bookkeeper's reference check, summed over the last try of each chunk: [expressions, inductive blocks,
        # mutual-block lists] (only the first two must be 0 for a join without a checker)
        "unresolved_references": [sum(((r["tries"][-1].get("receipt") or {}).get("references") or {}).get("unresolved_counts", [0, 0, 0])[i] for r in rows if r["tries"]) for i in range(3)],
        "unresolved_in_mutual_lists": sorted({h for r in rows if r["tries"] for h in ((((r["tries"][-1].get("receipt") or {}).get("references") or {}).get("unresolved_by_role") or {}).get("mutual_lists") or [])})[:10],
    }


def export_decl_names(files):
    """Declaration names in lean4export files (untrusted; a diagnostic only, never part of a verdict)."""
    out = set()
    for f in files:
        names = {0: ""}
        try:
            for line in open(f, encoding="utf-8", errors="replace"):
                try:
                    o = json.loads(line)
                except ValueError:
                    continue
                if not isinstance(o, dict):
                    continue
                if "in" in o and isinstance(o.get("str"), dict):
                    pre = names.get(o["str"].get("pre"), "?")
                    names[o["in"]] = (pre + "." if pre else "") + str(o["str"].get("str"))
                elif "in" in o and isinstance(o.get("num"), dict):
                    pre = names.get(o["num"].get("pre"), "?")
                    names[o["in"]] = (pre + "." if pre else "") + str(o["num"].get("i"))
                else:
                    for k in ("def", "thm", "opaque", "axiom", "quot", "inductive"):
                        v = o.get(k)
                        if isinstance(v, dict):
                            todo = [v]
                            while todo:
                                x = todo.pop()
                                if isinstance(x, dict):
                                    if isinstance(x.get("name"), int) and x["name"] in names:
                                        out.add((k, names[x["name"]]))
                                    todo.extend(y for y in x.values() if isinstance(y, (dict, list)))
                                elif isinstance(x, list):
                                    todo.extend(x)
        except OSError:
            pass
    return out


def check_side(result, side, proj, base, args, left, targets, need_kernel):
    """main()'s second half for one project of the rung: export, ingest, plan, receipts, join (stages `<side>_*`).
    need_kernel=False: receipts are fingerprints only and the join is `--no-kernel` (the challenge).
    Returns (stopped_at or None, the join's report or None, path of its table.bin)."""
    st = result["stages"]
    ok, rec, out = stage(["lean", "--print-libdir"], cwd=proj)
    libdir = out.strip().splitlines()[-1]
    exports = os.path.join(base, "exports")
    pk = os.path.join(proj, ".lake/packages")
    deps = [os.path.join(d, ".lake/build/lib/lean") for d in [os.environ.get("STRESS_STEPPER", "")] + [os.path.join(pk, p) for p in (os.listdir(pk) if os.path.isdir(pk) else [])] if d]
    deps = [d for d in deps if os.path.isdir(d)]
    ok, rec, out = stage(
        [sys.executable, os.path.join(os.path.dirname(HERE), "olean-export", "export_modules.py"), "--lib", os.path.join(proj, ".lake/build/lib/lean")] + [x for d in deps for x in ("--lib", d)] + ["--lib", libdir, "--root", "Stress", "--exporter", args.exporter, "--out", exports, "--jobs", "4"],
        timeout=left(),
    )
    st[side + "_export"] = rec
    if not ok:
        return side + "_export", None, None
    rec["detail"] = json.loads(out.strip().splitlines()[-1])

    if rung_wanted(args):  # diagnostic: which declarations of the generated modules each side has (before ingest deletes them)
        listed = open(os.path.join(exports, "modules.list")).read().split()
        result.setdefault("_decls", {})[side] = export_decl_names([x for x in listed if os.path.basename(x).startswith("Stress")])
    modules = [os.path.basename(x) for x in open(os.path.join(exports, "modules.list")).read().split()]
    first_stress = next((i for i, m in enumerate(modules) if m.startswith("Stress")), len(modules))
    tables, w = os.path.join(base, "tables"), os.path.join(base, "w")
    ok, rec, out = stage([os.environ["SPLITTER"], "ingest-modules", os.path.join(exports, "modules.list"), tables, "--delete-inputs"], timeout=left())
    st[side + "_ingest"] = rec
    if not ok:
        return side + "_ingest", None, None
    ing = json.loads(out.strip().splitlines()[-1])
    rec["detail"] = {k: ing.get(k) for k in ("decl_lines", "exprs", "bytes", "modules")}

    crossable(False)  # from here on the trusted programs run
    py = [sys.executable, os.path.join(os.path.dirname(HERE), "pipeline.py")]
    plan_cmd = py + ["plan", "--tables", tables, "--work", w, "--target-nodes", str(args.target_nodes)]
    if cut_at_files(result, args) and len(modules) - first_stress <= 400:
        plan_cmd += ["--one-per-module-from", str(first_stress)]
    ok, rec, _ = stage(plan_cmd)
    st[side + "_plan"] = rec
    if not ok:
        return side + "_plan", None, None

    def chunks_cmd(threads, cap):
        return py + ["chunks", "--tables", tables, "--work", w] + ([] if need_kernel else ["--no-kernel"]) + [
            "--threads", str(threads), "--mem-cap-gb", str(cap), "--budget-minutes", str(left() / 60), "--tag", "all"]

    name = side + ("_check" if need_kernel else "_receipts")
    ok, rec, _ = stage(chunks_cmd(4 if need_kernel else 1, args.mem_cap_gb), timeout=left() + 600)
    if not ok and need_kernel:
        # as main(): chunks the runner's memory could not hold, once more with disk as extra memory
        swap = result.get("swap_gb") or add_swap(os.path.dirname(base))  # base is <work>/<side>
        result["swap_gb"] = swap
        if swap:
            st[side + "_check_first_try"] = {k: rec[k] for k in ("seconds", "exit", "timed_out")}
            ok, rec, _ = stage(chunks_cmd(1, args.mem_cap_gb + swap), timeout=left() + 600)
    rec["detail"] = check_detail(w)
    rec["tail"] = rec["tail"][-300:]
    st[name] = rec
    if not ok:
        return name, None, None

    table, report = os.path.join(w, "table.bin"), os.path.join(w, "report.json")
    for stale in (table, report):
        if os.path.exists(stale):
            os.remove(stale)
    ok, rec, out = stage(py + ["join", "--work", w, "--permitted", AXIOMS, "--targets", ",".join(targets), "--require-target-axioms"] + ([] if need_kernel else ["--no-kernel"]))
    st[side + "_join"] = rec
    rep = json.load(open(report)) if os.path.exists(report) else None
    if rep:
        rec["detail"] = {k: rep.get(k) for k in ("verdict", "reason", "names", "table_digest", "targets", "kernel")}
    return (None if ok else side + "_join"), rep, table


def read_compare(exit_code, stdout, stderr):
    """`bookkeeper compare` as main.rs defines it: a JSON report on stdout ("format": "splitcheck-compare/1",
    "verdict": "accepted"/"rejected", "problems", "problem_count", ...) and exit 0 if accepted, 1 if rejected;
    on bad input it dies with exit 2 and a message on stderr. Accepted only if exit code and report agree."""
    try:
        rep = json.loads(stdout)
    except ValueError:
        rep = None
    rep = rep if isinstance(rep, dict) and rep.get("format") == "splitcheck-compare/1" else None
    out = {"exit": exit_code}
    if rep:
        out.update({k: rep.get(k) for k in ("challenge_names", "solution_names", "identical_definitions", "identical_statements", "targets", "problem_count", "solution_closed_over_challenge")})
        out["problems"] = (rep.get("problems") or [])[:10]
    if exit_code == 0 and rep and rep.get("verdict") == "accepted" and rep.get("problem_count") == 0:
        out.update(verdict="accepted", reason=None)
    elif exit_code == 1 and rep and rep.get("verdict") == "rejected":
        out.update(verdict="rejected", reason=f"{rep.get('problem_count')} problem(s): " + "; ".join((rep.get("problems") or [])[:3]))
    else:
        out.update(verdict="error", reason=f"exit {exit_code}, report {'unreadable' if not rep else rep.get('verdict')}: " + ((stderr or "") + (stdout or ""))[-400:])
    return out


def side_summary(rep, join_ok):
    """The part of a join report the rung records for one side."""
    rep = rep or {}
    return {"join_ok": bool(join_ok), "verdict": rep.get("verdict"), "reason": rep.get("reason"), "table_digest": rep.get("table_digest"),
            "names": rep.get("names"), "axioms": rep.get("axioms"), "closed_by": rep.get("closed_by"), "kernel_required": (rep.get("kernel") or {}).get("required"), "targets": rep.get("targets")}


def assemble_rung(challenge, solution, library, compare, targets, seconds):
    """The rung's block in result.json and its verdict. It passes only if the solution's and the stepper
    library's joins accepted with kernel acceptance required (the unmodified checker on every chunk), the
    challenge's join accepted with its reference check (closed: the table was made without a checker), and the
    compare accepted every target with the challenge's statement. The challenge's own acceptance is never a
    pass: nothing on that side is checked."""
    why = []
    if not (challenge.get("join_ok") and challenge.get("verdict") == "accepted"):
        why.append("challenge: its table was not joined whole")
    elif challenge.get("closed_by") != "reference check":
        why.append("challenge: its join did not check that the table is closed")
    for side, rep in (("solution", solution), ("stepper library", library)):
        if not (rep.get("join_ok") and rep.get("verdict") == "accepted" and rep.get("kernel_required") is True):
            why.append(f"{side}: not accepted by a join that requires the checker's acceptance of every chunk")
    if (compare or {}).get("verdict") != "accepted":
        why.append("compare: " + str((compare or {}).get("verdict") or "not run"))
    else:
        proved = {t.get("name") for t in compare.get("targets") or [] if t.get("proved_with_challenge_statement") is True}
        if not targets or proved != set(targets):
            why.append("compare: not every target is proved with the challenge's statement")
    return {"challenge": challenge, "solution": solution, "library": library, "compare": compare, "seconds": seconds, "pass": not why, "why_not": why}


def stepper_rung(args, prior=None, result_path=None):
    """The case through the stepper rung (see the comment above STEPPER_LINES). Writes result.json and exits.
    Reached by hand (--stepper-rung) or by automatic routing from main() (to_stepper_route): then `prior` says how
    the normal route ended and `result_path` is where the case's one result file goes."""
    work = os.path.abspath(args.work)
    os.makedirs(work, exist_ok=True)
    deadline = time.time() + args.budget_minutes * 60
    left = lambda: max(60, deadline - time.time())  # noqa: E731
    result = {"shape": args.shape, "size": args.size, "pass": False, "stopped_at": None, "stages": Stages(work), "compiled_by": "stepper_rung", "editor_index_skipped": True}
    if prior is not None:
        result["routed"] = "automatic"
        result["first_route"] = prior
    sides = {"challenge": {"kernel_checked": False}, "solution": {"kernel_checked": True}, "stepperlib": {"kernel_checked": True}}
    reports = {"challenge": (None, False), "solution": (None, False), "stepperlib": (None, False)}
    cmp_out = {}

    def finish(stopped_at=None):
        secs = {s: round(sum(v.get("seconds", 0) for k, v in result["stages"].items() if k.startswith(s + "_")), 1) for s in ("challenge", "solution", "stepperlib")}
        secs["compare"] = result["stages"].get("compare", {}).get("seconds", 0)
        secs["generate"] = result["stages"].get("generate", {}).get("seconds", 0)
        ch = dict(sides["challenge"], **side_summary(*reports["challenge"]))
        so = dict(sides["solution"], **side_summary(*reports["solution"]))
        so["check"] = (result["stages"].get("solution_check") or {}).get("detail")
        lib = dict(sides["stepperlib"], **side_summary(*reports["stepperlib"]))
        block = assemble_rung(ch, so, lib, cmp_out or None, (result.get("source") or {}).get("targets") or [], secs)
        result["stepper_rung"] = block
        dn = result.pop("_decls", {})
        if "challenge" in dn and "solution" in dn:  # untrusted diagnostic: what the stepped copy declares that the original does not
            extra = sorted(x for x in dn["solution"] - dn["challenge"] if "._step_" not in x[1] and "._val_" not in x[1])
            result["solution_only_declarations"] = {"count": len(extra), "first": [f"{k} {n}" for k, n in extra[:60]]}
        result["stopped_at"] = stopped_at if stopped_at or block["pass"] else "stepper_rung"
        result["pass"] = result["stopped_at"] is None and block["pass"]
        # judged by the same rule as the normal route (judge(), gen.py EXPECT), so every grid case carries one
        # verdict-against-expectation whichever route it took. The rung only proves acceptance: a case built to be
        # rejected, or to name its axioms, is not judged here and does not pass here.
        expect = (result.get("source") or {}).get("expect") or {"verdict": "accepted"}
        if expect.get("verdict", "accepted") == "accepted" and "target_axioms" not in expect:
            met, why = result["pass"], ("accepted as expected" if result["pass"] else f"expected accepted, stopped at {result['stopped_at']}")
        else:
            met, why = False, f"expects {expect}: not judged by the stepper rung"
        result["expectation"] = {"expect": expect, "met": met, "why": why}
        result["pass"] = result["pass"] and met
        result["total_seconds"] = round(stages_seconds(result["stages"]) + ((prior or {}).get("total_seconds") or 0), 1)
        json.dump(result, open(result_path or os.path.join(work, "result.json"), "w"), indent=1)
        print(json.dumps({k: result.get(k) for k in ("shape", "size", "pass", "stopped_at", "compiled_by", "total_seconds")}))
        sys.exit(0 if result["pass"] else 1)

    stepper = os.environ.get("STRESS_STEPPER", "")
    if args.shape.endswith("step") or not os.path.isdir(stepper):
        result["stepper_rung_error"] = "a *step shape already has the stepper on" if args.shape.endswith("step") else "$STRESS_STEPPER is not a folder"
        finish("stepper_rung_setup")

    crossable(True)
    proj, stepped = os.path.join(work, "lib"), os.path.join(work, "lib-stepped")
    ok, rec, out = stage([sys.executable, os.path.join(HERE, "gen.py"), args.shape, str(args.size), proj])
    if not ok:
        result["stages"]["generate"] = rec
        finish("generate")
    result["source"] = json.loads(out)
    result["stages"]["generate"] = {"seconds": rec["seconds"]}
    targets = result["source"]["targets"]
    sides["challenge"]["source_sha256"] = tree_sha256(proj)
    sides["challenge"]["source_is_generated"] = sides["challenge"]["source_sha256"] == result["source"].get("source_sha256")
    mode = stepper_mode()
    if mode == "emit":
        result["stepper_mode"] = "emit"
    try:
        sides["solution"].update(make_stepped_copy(proj, stepped, stepper, mode))  # before any build: source files only
    except (OSError, ValueError) as e:
        result["stepper_rung_error"] = f"making the stepped copy: {e}"
        finish("solution_prepare")

    # 1. challenge: the original, kernel off, fingerprints only (nothing on this side is ever trusted)
    ok, by, skipped, _, _ = compile_ladder(result, "challenge", proj, work, args, left, kernel_always_off=True)
    sides["challenge"].update(compiled_by=by, lean_kernel_skipped=skipped)
    if not ok:
        finish("challenge_compile")
    stopped, rep, ch_table = check_side(result, "challenge", proj, os.path.join(work, "challenge"), args, left, targets, need_kernel=False)
    reports["challenge"] = (rep, stopped is None)
    if stopped:
        finish(stopped)

    # 2. solution: the stepped copy through the normal path, every chunk checked by the unmodified checker
    crossable(True)
    if mode == "emit":  # streaming stepper: prefix modules, then the generator writes the parts (see emit_parts)
        stopped = emit_parts(result, stepped, work, args, left, sides["solution"]["emit"], stepper)
        if stopped:
            finish(stopped)
    ok, by, skipped, lake, lake_env = compile_ladder(result, "solution", stepped, work, args, left)
    sides["solution"].update(compiled_by=by, lean_kernel_skipped=skipped)
    result["lean_kernel_skipped"] = skipped  # of the library that is checked, as in main()
    if not ok:
        finish("solution_compile")
    stopped, rep, so_table = check_side(result, "solution", stepped, os.path.join(work, "solution"), args, left, targets, need_kernel=True)
    reports["solution"] = (rep, stopped is None)
    if stopped:
        finish(stopped)

    # 3. stepper library: `import Stepper` alone through the normal path, for the allow table of the compare
    libproj = os.path.join(work, "stepperlib-src")
    try:
        with open(os.path.join(proj, "lean-toolchain"), encoding="utf-8") as h:
            make_stepper_lib_project(libproj, h.read(), stepper)
    except (OSError, ValueError) as e:
        result["stepper_rung_error"] = f"making the stepper library project: {e}"
        finish("stepperlib_prepare")
    crossable(True)
    ok, by, _, _, _ = compile_ladder(result, "stepperlib", libproj, work, args, left)
    sides["stepperlib"].update(compiled_by=by)
    if not ok:
        finish("stepperlib_compile")
    stopped, rep, lib_table = check_side(result, "stepperlib", libproj, os.path.join(work, "stepperlib"), args, left, [], need_kernel=True)
    reports["stepperlib"] = (rep, stopped is None)
    if stopped:
        finish(stopped)

    # 4. compare (trusted, strict): the solution proves the challenge's statements from the same definitions, and
    #    both tables closed (the challenge's by its join's reference check), so nothing else is needed
    cmd = [os.environ["BOOKKEEPER"], "compare", "--challenge", ch_table, "--solution", so_table, "--targets", ",".join(targets), "--permitted", AXIOMS]
    start = time.time()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, errors="replace", timeout=left())
        code, sout, serr = p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        code, sout, serr = None, "", "timed out"
    cmp_out.update(read_compare(code, sout, serr))
    result["stages"]["compare"] = {"seconds": round(time.time() - start, 1), "exit": code, "timed_out": code is None, "tail": (serr + sout)[-600:],
                                   "detail": {k: cmp_out.get(k) for k in ("verdict", "reason", "problem_count")}}
    if cmp_out["verdict"] != "accepted":
        finish("compare")
    if skipped:
        second_kernel(result, stepped, lake, lake_env, args, left)  # as main(): informative only, never a reason to fail
    finish(None)


KERNEL_DECISION = re.compile(r"decide\s*\+kernel|decide\s*\(\s*config\s*:=\s*\{[^}]*kernel\s*:=\s*true")


def kernel_decision_sites(proj):
    """How many proofs in the library's own source (not its dependencies) are kernel computations the stepper can
    take over (`decide +kernel`, also in its older spelling). Read from the source text: untrusted, used only to
    choose a route."""
    n = 0
    for root, dirs, files in os.walk(proj):
        dirs[:] = [d for d in dirs if d != ".lake" and not d.startswith(".")]
        for f in files:
            if f.endswith(".lean"):
                try:
                    n += len(KERNEL_DECISION.findall(open(os.path.join(root, f), encoding="utf-8", errors="replace").read()))
                except OSError:
                    pass
    return n


def stepper_route_wanted(args, proj, w, rec):
    """The rule for sending a case to the stepper rung by itself (no hand setting): the check's first try ended
    for want of room (memory, stack or time) and the checker refused nothing, and the library has proofs by kernel
    computation. A refusal is never routed around. Off with $STRESS_AUTO_STEPPER=0."""
    if os.environ.get("STRESS_AUTO_STEPPER", "1") == "0":
        return False, "automatic stepper routing is off"
    if args.shape.endswith("step") or not os.path.isdir(os.environ.get("STRESS_STEPPER", "")):
        return False, "no stepper here (or the stepper is already on)"
    path = os.path.join(w, "chunks-all.jsonl")
    rows = [json.loads(line) for line in open(path)] if os.path.exists(path) else []
    endings = {}
    for r in rows:
        for t in r.get("tries", []):
            endings[t.get("ended")] = endings.get(t.get("ended"), 0) + 1
    if endings.get("refused"):
        return False, f"the checker refused {endings['refused']} tries: a refusal is not routed around"
    if not (endings.get("memory") or endings.get("stack") or rec.get("timed_out")):
        return False, f"not a shortage of room: endings {endings}"
    sites = kernel_decision_sites(proj)
    if not sites:
        return False, "no proof by kernel computation in the source"
    return True, f"out of room (endings {endings}, timed out {rec.get('timed_out')}) with {sites} proof(s) by kernel computation"


def to_stepper_route(args, work, result, rec, left):
    """Leave the normal route for the stepper rung, keeping how the normal route ended. Frees the normal route's
    tables and chunks first (the stepper rung makes its own), so the disk is there for it."""
    prior = {k: result.get(k) for k in ("compiled_by", "lean_kernel_skipped", "swap_gb", "route")}
    prior["stopped_at"] = "check"
    prior["check_first_try"] = {k: rec.get(k) for k in ("seconds", "exit", "timed_out")}
    prior["stages"] = {k: {x: v.get(x) for x in ("seconds", "exit", "timed_out")} for k, v in result["stages"].items()}
    prior["total_seconds"] = round(stages_seconds(result["stages"]) + (rec.get("seconds") or 0), 1)
    for d in ("tables", "w", "exports", "lib"):
        shutil.rmtree(os.path.join(work, d), ignore_errors=True)
    sub = argparse.Namespace(**vars(args))
    sub.work = os.path.join(work, "stepper-route")
    sub.budget_minutes = left() / 60
    return stepper_rung(sub, prior=prior, result_path=os.path.join(work, "result.json"))


def cut_at_files(result, args):
    """Whether this case's chunks are cut at file boundaries: the generator says so (gen.py CUT_AT_FILES); results
    from an older generator that does not say fall back to its list."""
    src = result.get("source") or {}
    if "cut_at_files" in src:
        return bool(src["cut_at_files"])
    return args.shape in ("unfold", "chain", "defcone", "fanin", "modules", "sorrydep")


def judge(expect, join_ok, detail):
    """Did the join give the verdict this case expects (gen.py EXPECT)? Returns (met, why). A good library must be
    accepted with each target proved; a negative test must be rejected for the named reason; a positive axiom test
    must be accepted with exactly the named axioms under its targets. The verdict itself is always the trusted
    join's: this only compares it with what the case was built to show."""
    detail = detail or {}
    verdict, reason = detail.get("verdict"), detail.get("reason") or ""
    want = expect.get("verdict", "accepted")
    if want == "rejected":
        if join_ok or verdict != "rejected":
            return False, f"expected rejected, got {verdict}"
        if expect.get("reason_has") and expect["reason_has"] not in reason:
            return False, f"rejected, but not for {expect['reason_has']!r}: {reason[:200]}"
        return True, "rejected as expected"
    if not join_ok or verdict != "accepted":
        return False, f"expected accepted, got {verdict}: {reason[:200]}"
    if "target_axioms" in expect:
        for t in detail.get("targets") or []:
            got = t.get("axioms")
            if got is None or sorted(got) != sorted(expect["target_axioms"]):
                return False, f"target {t.get('name')} axioms {got}, expected {expect['target_axioms']}"
    return True, "accepted as expected"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--shape", required=True)
    ap.add_argument("--size", type=int, required=True)
    ap.add_argument("--work", required=True)
    ap.add_argument("--exporter", required=True)
    ap.add_argument("--target-nodes", type=int, default=1_500_000)
    ap.add_argument("--budget-minutes", type=float, default=300)
    ap.add_argument("--mem-cap-gb", type=float, default=12)
    ap.add_argument("--stepper-rung", action="store_true", help="the stepper rung instead of the normal path (also $STRESS_STEPPER_RUNG=1); see stepper_rung()")
    args = ap.parse_args()
    os.makedirs(args.work, exist_ok=True)
    os.environ.setdefault("MEMGUARD_DIR", os.path.abspath(args.work))  # memory guard's disk-as-memory chunks go here
    if rung_wanted(args):
        return stepper_rung(args)
    work = os.path.abspath(args.work)
    os.makedirs(work, exist_ok=True)
    deadline = time.time() + args.budget_minutes * 60
    left = lambda: max(60, deadline - time.time())  # noqa: E731
    result = {"shape": args.shape, "size": args.size, "pass": False, "stopped_at": None, "stages": Stages(work)}

    def finish(stopped_at=None):
        result["stopped_at"] = stopped_at
        result["pass"] = stopped_at is None
        result["total_seconds"] = round(stages_seconds(result["stages"]), 1)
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
    #      compile fails. Under the relay there is no memory group; there the memory guard (memguard.py, in
    #      stage()) is what keeps the runner alive: it adds disk as memory while it can, then stops the rung.
    lake, lake_env = lean_shim(work, proj)
    frugal = os.environ.get("FRUGAL_BIN")
    # FRUGAL_ROLL: a long file is written as a chain of small compiled modules as it goes (DESIGN-cannon.md 2.1);
    # FRUGAL_PRUNE: each process reads only its stretch of the text and loads only the parts it names (2.2)
    with_frugal = dict(lake_env, FRUGAL_BIN=frugal, FRUGAL_MAX_MB=os.environ.get("FRUGAL_MAX_MB", "2500"),
                       FRUGAL_ROLL=os.environ.get("FRUGAL_ROLL", "1"), FRUGAL_PRUNE=os.environ.get("FRUGAL_PRUNE", "1"),
                       FRUGAL_WINDOW=os.environ.get("FRUGAL_WINDOW", "20000"),
                       # one index for the whole project: a file loads copies of the earlier files' constants it names,
                       # not everything below it (sliced imports, DESIGN-cannon.md 2.3)
                       FRUGAL_PROJECT_DB=project_db(work, proj),
                       FRUGAL_PROCS_LOG=os.path.join(work, "frugal-procs.jsonl")) if frugal else lake_env
    without = {k: v for k, v in lake_env.items() if k != "FRUGAL_BIN"}
    result["editor_index_skipped"] = True

    def kernel_off():
        if not result.get("lean_kernel_skipped"):
            with open(os.path.join(proj, "lakefile.toml"), "a") as f:
                f.write('weakLeanArgs = ["-Ddebug.skipKernelTC=true"]\n')
            result["lean_kernel_skipped"] = True

    rungs = ladder_rungs(result, "main", proj, with_frugal, without, frugal)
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
        fresh_start_for(name, proj, work)
        # the stage's memory limit is held by the memory guard, so it is the same under the relay
        group = (args.mem_cap_gb, swap)
        ok, rec, _ = stage(build_command(proj, work, lake, env_, result), cwd=proj, timeout=left(), env=dict(env_, LEAN_PATH=os.path.join(proj, ".lake", "build", "lib", "lean")) if "FRUGAL_BIN" in env_ else env_, cgroup=group)
        if ok or rec["timed_out"] or any("Unknown" in e for e in rec["first_errors"]):
            result["compiled_by"] = name if ok else None
            break
        result["stages"]["compile_" + name] = rec
    result["stages"]["compile"] = rec
    frugal_summary(result, work, proj)
    # the chain rung is the route meant for one command too large for a process, not a fallback hiding a fault
    if ok and result.get("compiled_by") not in (rungs[0][0], "frugal_chain"):
        # passed, but not on the route meant for it: a fault of that route that the fallback hid (12-04: `width`
        # passed on stock Lean for a lock in the project index and a bad argument in the kernel-off rung). Said
        # loudly and kept in the result, so the board can show it.
        first = result["stages"].get("compile_" + rungs[0][0], {})
        result["fell_back"] = {"meant": rungs[0][0], "by": result.get("compiled_by"), "first_tail": (first.get("tail") or "")[-600:]}
        print(f"::warning::{args.shape} {args.size}: compiled by the fallback {result.get('compiled_by')}, not {rungs[0][0]}")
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
    if cut_at_files(result, args) and len(modules) - first_stress <= 400:
        plan_cmd += ["--one-per-module-from", str(first_stress)]
    ok, rec, _ = stage(plan_cmd)
    ok, rec, _ = stage(py + ["chunks", "--tables", tables, "--work", w, "--threads", "4", "--mem-cap-gb", str(args.mem_cap_gb), "--budget-minutes", str(left() / 60), "--tag", "all"], timeout=left() + 600)
    if not ok:
        # Automatic routing: a check that ran out of room (nothing refused) on a library with proofs by kernel
        # computation goes to the stepper rung, which cuts such a computation into small checked theorems;
        # disk as memory only postpones it (see stepper_route_wanted). Without that, as before:
        go, why = stepper_route_wanted(args, proj, w, rec)
        result["route"] = {"stepper_wanted": go, "why": why}
        if go:
            return to_stepper_route(args, work, result, rec, left)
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
    ok, rec, out = stage(py + ["join", "--work", w, "--permitted", AXIOMS, "--targets", target, "--require-target-axioms"])
    result["stages"]["join"] = rec
    if os.path.exists(os.path.join(w, "report.json")):
        rep = json.load(open(os.path.join(w, "report.json")))
        result["stages"]["join"]["detail"] = {k: rep[k] for k in ("verdict", "reason", "names", "table_digest", "targets")}
    expect = result["source"].get("expect") or {"verdict": "accepted"}
    met, why = judge(expect, ok, result["stages"]["join"].get("detail"))
    result["expectation"] = {"expect": expect, "met": met, "why": why}
    if ok and result.get("lean_kernel_skipped"):
        second_kernel(result, proj, lake, lake_env, args, left)
    finish(None if met else "join")


if __name__ == "__main__":
    main()
