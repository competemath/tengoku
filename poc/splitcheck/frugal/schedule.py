#!/usr/bin/env python3
"""UNTRUSTED. Compiles a Lean project's own modules in import order, without Lake (DESIGN-cannon.md 2.3).

    schedule.py --src DIR --lib OUT --root MOD [--root MOD ...] [--jobs N] [--work DIR] [--lean-arg ARG ...] -- CMD...

Every module reachable from the roots whose source is under DIR (`A/B.lean` for `A.B`) is compiled by
`CMD... <file> -o <OUT/A/B.olean> --module A.B <lean args>` (normally `driver.py <frugal>`), as soon as every
project module it imports is compiled, up to N at a time. Modules outside DIR (the toolchain, packages) are found by
the compiler itself on its search path (LEAN_PATH).

Why not Lake: Lake hands each module the list of every module below it (its "setup" file, which the compiler reads
whole), so in a project where each file imports the one before, file n costs n before it compiles anything: the
project costs the square of its length. Here a module is given nothing but its own file; with sliced imports
(FRUGAL_PROJECT_DB) it loads only what it names.

The import graph lives in a small database on disk (`<work>/schedule.sqlite`), not in memory, so its size is bounded
by the disk. Imports are read from each file's header here only to order the work: if a module fails because a
project module it needs was not compiled yet (an import this reader missed), it waits for that module and runs
again. Nothing here decides what is accepted: it only produces compiled files, which the checker then checks.

Exit 0 if every module compiled; 1 otherwise (the first lines of each failure are printed, and a module whose
import failed is not tried).
"""
import argparse
import os
import re
import sqlite3
import subprocess
import sys
import tempfile
import time

NAME = r"(?:«[^»]*»|[^\s«»]+)"


def strip_comments(text):
    """The text without `--` line comments and (nested) `/- -/` block comments."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def header_imports(path):
    """The modules a file's header imports (as written). Reads only the start of the file."""
    with open(path, encoding="utf-8", errors="replace") as h:
        text = h.read(1 << 20)
    toks = strip_comments(text).split()
    imports, i = [], 0
    while i < len(toks) and toks[i] in ("module", "prelude"):
        i += 1
    while i < len(toks):
        j = i
        while j < len(toks) and toks[j] in ("public", "meta"):
            j += 1
        if j >= len(toks) or toks[j] != "import":
            break
        j += 1
        if j < len(toks) and toks[j] == "all":
            j += 1
        if j >= len(toks) or not re.fullmatch(NAME + r"(?:\." + NAME + r")*", toks[j]):
            break
        imports.append(toks[j])
        i = j + 1
    return imports


def mod_path(root, mod, ext):
    parts = [p.strip("«»") for p in re.findall(NAME, mod.replace(".", " "))]
    return os.path.join(root, *parts) + ext


def main(argv):
    if "--" not in argv:
        sys.exit(__doc__)
    k = argv.index("--")
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", required=True)
    ap.add_argument("--lib", required=True)
    ap.add_argument("--root", action="append", required=True)
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    ap.add_argument("--work", default=None)
    ap.add_argument("--lean-arg", action="append", default=[])
    a = ap.parse_args(argv[:k])
    cmd = argv[k + 1 :]
    work = a.work or a.lib
    os.makedirs(work, exist_ok=True)
    dbf = os.path.join(work, "schedule.sqlite")
    for f in (dbf, dbf + "-wal", dbf + "-shm"):
        if os.path.exists(f):
            os.remove(f)  # always a fresh build: the caller starts again from nothing when it changes anything
    db = sqlite3.connect(dbf)
    db.execute("pragma journal_mode=wal")
    db.execute("create table modules (name text primary key, path text, state text, pending integer, tries integer default 0)")
    db.execute("create table edges (imp text not null, mod text not null)")
    db.execute("create index edges_imp on edges (imp)")
    db.execute("create index modules_ready on modules (state, pending)")

    # the graph: every project module reachable from the roots (one file read at a time; the frontier is in the db)
    t0 = time.time()
    for r in a.root:
        p = mod_path(a.src, r, ".lean")
        if os.path.exists(p):
            db.execute("insert or ignore into modules values (?, ?, 'new', 0, 0)", (r, p))
    while True:
        batch = db.execute("select name, path from modules where state = 'new' limit 1000").fetchall()
        if not batch:
            break
        for name, path in batch:
            deps = [m for m in dict.fromkeys(header_imports(path)) if os.path.exists(mod_path(a.src, m, ".lean"))]
            for m in deps:
                db.execute("insert or ignore into modules values (?, ?, 'new', 0, 0)", (m, mod_path(a.src, m, ".lean")))
            db.executemany("insert into edges values (?, ?)", ((m, name) for m in deps))
            db.execute("update modules set state = 'wait', pending = ? where name = ?", (len(deps), name))
        db.commit()
    total = db.execute("select count(*) from modules").fetchone()[0]
    print(f"schedule: {total} modules, graph read in {time.time() - t0:.1f} s", flush=True)

    pdb_path = os.environ.get("FRUGAL_PROJECT_DB")
    if pdb_path:
        # the project index every driver shares: made (and switched to WAL) once here, before N drivers race for it
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        import driver
        driver.open_project(pdb_path).close()

    running = {}  # Popen -> (name, log file)
    done = failed = 0
    last_note = time.time()

    def finish(name, ok):
        nonlocal done, failed
        if ok:
            done += 1
            db.execute("update modules set state = 'done' where name = ?", (name,))
            db.execute("update modules set pending = pending - 1 where name in (select mod from edges where imp = ?)", (name,))
        else:
            failed += 1
            db.execute("update modules set state = 'fail' where name = ?", (name,))
        db.commit()

    while True:
        free = a.jobs - len(running)
        if free > 0:
            for name, path in db.execute("select name, path from modules where state = 'wait' and pending = 0 limit ?", (free,)).fetchall():
                olean = mod_path(a.lib, name, ".olean")
                os.makedirs(os.path.dirname(olean), exist_ok=True)
                log = tempfile.TemporaryFile()
                p = subprocess.Popen(cmd + [path, "-o", olean, "--module", name] + a.lean_arg, stdout=log, stderr=subprocess.STDOUT)
                running[p] = (name, log)
                db.execute("update modules set state = 'run', tries = tries + 1 where name = ?", (name,))
            db.commit()
        if not running:
            break
        time.sleep(0.02)
        for p in [p for p in running if p.poll() is not None]:
            name, log = running.pop(p)
            if p.returncode == 0:
                finish(name, True)
                log.close()
                continue
            log.seek(0)
            text = log.read().decode("utf-8", "replace")
            log.close()
            # a project module it needs is not compiled yet (an import the header reader missed): wait for it
            missing = [m for m in re.findall(r"of module (\S+) does not exist", text)
                       if db.execute("select state from modules where name = ?", (m,)).fetchone() in (("wait",), ("run",))]
            tries = db.execute("select tries from modules where name = ?", (name,)).fetchone()[0]
            if missing and tries < 5:
                db.executemany("insert into edges values (?, ?)", ((m, name) for m in missing))
                db.execute("update modules set state = 'wait', pending = pending + ? where name = ?", (len(missing), name))
                db.commit()
                continue
            print(f"schedule: {name} failed (exit {p.returncode}):\n" + "\n".join(text.strip().splitlines()[-15:]), flush=True)
            finish(name, False)
        if time.time() - last_note > 60:
            print(f"schedule: {done}/{total} compiled, {len(running)} running, {failed} failed, {time.time() - t0:.0f} s", flush=True)
            last_note = time.time()
    blocked = db.execute("select count(*) from modules where state = 'wait'").fetchone()[0]
    print(f"schedule: {done}/{total} compiled, {failed} failed, {blocked} not tried (an import failed), {time.time() - t0:.0f} s", flush=True)
    db.close()
    return 0 if done == total else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
