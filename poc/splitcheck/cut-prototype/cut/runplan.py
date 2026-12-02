#!/usr/bin/env python3
"""Run a cut plan:  runplan.py <workdir> <Mod> [--ilean] [--check 'Decl.name'] [--quiet]
Compiles every file of <workdir>/<Mod>/plan.json in order with plain `lean -o`, one process per file,
and reports wall time and peak RSS per file, the sum of wall times and the largest peak RSS."""
import json, os, re, subprocess, sys, time
work, mod = sys.argv[1:3]
plan = json.load(open(os.path.join(work, mod, "plan.json")))["plan"]
build = os.path.join(work, "build")
os.makedirs(os.path.join(build, mod), exist_ok=True)
env = dict(os.environ, LEAN_PATH=build)
rows = []
if "--check" in sys.argv:
    name = sys.argv[sys.argv.index("--check") + 1]
    with open(os.path.join(work, mod, "Check.lean"), "w") as f:
        f.write(f"import {mod}.Final\n#print axioms {name}\n")
    snapmode = isinstance(plan[0], dict)
    if snapmode:  # the final file is not importable under a module path here: append the check to a copy of it
        with open(os.path.join(work, mod, "Check.lean"), "w") as f:
            f.write(open(os.path.join(work, mod, "Final.lean")).read() + f"\n#print axioms {name}\n")
        plan = plan + [{"name": "Check", "load": "Prefix", "save": False}]
    else:
        plan = plan + [("Check", ["Final"])]
for entry in plan:
    name = entry["name"] if isinstance(entry, dict) else entry[0]
    cmd = ["/usr/bin/time", "-l", "lean", "-o", os.path.join(build, mod, name + ".olean")]
    if isinstance(entry, dict):  # one-module layout: start from / leave behind an elaboration snapshot
        if entry["load"]: cmd += ["--incr-load", os.path.join(build, mod, entry["load"] + ".snap")]
        if entry["save"]: cmd += ["--incr-save", os.path.join(build, mod, name + ".snap")]
    if "--ilean" in sys.argv and name == "Final": cmd += ["-i", os.path.join(build, mod, name + ".ilean")]
    cmd.append(os.path.join(work, mod, name + ".lean"))
    t = time.time(); r = subprocess.run(cmd, capture_output=True, text=True, env=env, cwd=work); wall = time.time() - t
    rss = int(re.search(r"(\d+)\s+maximum resident set size", r.stderr).group(1)) / 2**20
    msgs = (r.stdout + "\n".join(l for l in r.stderr.splitlines() if not re.match(r"\s+\d", l))).strip()
    rows.append((name, wall, rss, r.returncode))
    if r.returncode != 0 or name in ("Skel", "Final", "Check", "Prefix") and "--quiet" not in sys.argv:
        print(f"[{name}] exit {r.returncode}: {msgs[:1500]}")
    if r.returncode != 0: break
pieces = [x for x in rows if re.fullmatch(r"P\d+", x[0])]
for n, w, m, rc in rows:
    if not re.fullmatch(r"P\d+", n): print(f"{n:6s} {w:7.2f} s {m:7.0f} MB")
if pieces:
    print(f"pieces {len(pieces)}: wall sum {sum(x[1] for x in pieces):.2f} s, max {max(x[1] for x in pieces):.2f} s, peak RSS max {max(x[2] for x in pieces):.0f} MB")
tot = [x for x in rows if x[0] != "Check"]
print(f"TOTAL (sequential) {sum(x[1] for x in tot):.2f} s, largest peak RSS {max(x[2] for x in tot):.0f} MB, ok={all(x[3] == 0 for x in rows)}")
