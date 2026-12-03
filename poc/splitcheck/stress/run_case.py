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


def make_stepped_copy(src, dst, stepper_path):
    """Copy the project's source (no build folder) and switch the stepper on in it: the two lines in every module
    that contains `decide +kernel`, the stepper as a Lake dependency. A plain text edit, whatever the shape."""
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


def compile_ladder(result, side, proj, work, args, left, kernel_always_off=False):
    """main()'s compile ladder for one project of the rung (stages `<side>_compile[_<rung>]`). With
    kernel_always_off only the rungs with Lean's kernel off are tried (the challenge: its compile is never
    trusted, only its statements are compared). Returns (ok, compiled_by, lean_kernel_skipped, lake, lake_env)."""
    lake, lake_env = lean_shim(work, proj)
    frugal = os.environ.get("FRUGAL_BIN")
    with_frugal = dict(lake_env, FRUGAL_BIN=frugal, FRUGAL_MAX_MB=os.environ.get("FRUGAL_MAX_MB", "2500")) if frugal else lake_env
    without = {k: v for k, v in lake_env.items() if k != "FRUGAL_BIN"}
    rungs = [("frugal" if frugal else "stock", with_frugal, False, 0), ("kernel_off", with_frugal, True, 0)]
    if frugal:
        rungs.append(("stock_lean", without, True, 0))
    rungs.append(("disk_as_memory", with_frugal, True, 1))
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
        group = None if os.environ.get("RELAY_CROSSABLE") else (args.mem_cap_gb, swap)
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
    if args.shape in ("unfold", "chain", "defcone", "fanin", "modules") and len(modules) - first_stress <= 400:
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
    ok, rec, out = stage(py + ["join", "--work", w, "--permitted", AXIOMS, "--targets", ",".join(targets)] + ([] if need_kernel else ["--no-kernel"]))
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


def stepper_rung(args):
    """The case through the stepper rung (see the comment above STEPPER_LINES). Writes result.json and exits."""
    work = os.path.abspath(args.work)
    os.makedirs(work, exist_ok=True)
    deadline = time.time() + args.budget_minutes * 60
    left = lambda: max(60, deadline - time.time())  # noqa: E731
    result = {"shape": args.shape, "size": args.size, "pass": False, "stopped_at": None, "stages": {}, "compiled_by": "stepper_rung", "editor_index_skipped": True}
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
        result["total_seconds"] = round(sum(s.get("seconds", 0) for s in result["stages"].values()), 1)
        json.dump(result, open(os.path.join(work, "result.json"), "w"), indent=1)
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
    try:
        sides["solution"].update(make_stepped_copy(proj, stepped, stepper))  # before any build: source files only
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
    if rung_wanted(args):
        return stepper_rung(args)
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
