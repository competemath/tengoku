#!/usr/bin/env python3
"""Cut an UNMODIFIED Lean file from outside:  autocut.py <src.lean> <workdir> <Decl.name> [--min B] [--max B]
1. writes a setup file that adds `import CutAuto` to the file's own imports (the source is not touched);
2. record pass on the original file: goals recorded, piece files written by the elaborator hook;
3. snapshot of the file up to the declaration; every piece runs from it in its own process;
4. final pass on the original file: big nodes become references to the pieces. `#print axioms` at the end."""
import json, os, re, subprocess, sys, time
src, work, decl = sys.argv[1:4]
arg = lambda n, d: sys.argv[sys.argv.index(n) + 1] if n in sys.argv else d
work = os.path.abspath(work); os.makedirs(work, exist_ok=True)
here = os.path.dirname(os.path.abspath(__file__))
env = dict(os.environ, LEAN_PATH=os.environ.get("CUT_BUILD", os.path.join(here, "build")))
imports = re.findall(r"^import\s+(\S+)", open(src).read(), re.M) or ["Init"]
setup = {"name": "Auto", "isModule": False, "imports": [{"module": m, "importAll": False, "isExported": True, "isMeta": False} for m in imports + ["CutAuto"]], "importArts": {}, "dynlibs": [], "plugins": [], "options": {}}
sj = os.path.join(work, "setup.json"); json.dump(setup, open(sj, "w"))
opts = [f"-Dcut.auto.dir={work}", f"-Dcut.auto.min={arg('--min', '2000')}", f"-Dcut.auto.max={arg('--max', '20000')}"]
rows = []
def run(label, args, quiet=False):
    t = time.time(); r = subprocess.run(["/usr/bin/time", "-l", "lean", "--setup", sj] + args, capture_output=True, text=True, env=env); w = time.time() - t
    rss = int(re.search(r"(\d+)\s+maximum resident set size", r.stderr).group(1)) / 2**20
    rows.append((label, w, rss, r.returncode))
    out = (r.stdout + "\n".join(l for l in r.stderr.splitlines() if not re.match(r"\s+\d", l))).strip()
    if out and not quiet or r.returncode: print(f"[{label}] exit {r.returncode}: {out[:600]}")
    return r.returncode
run("record", opts + ["-Dcut.auto=record", "-DElab.async=false", "-o", os.path.join(work, "Skel.olean"), src])
run("prefix", ["--incr-save", os.path.join(work, "Prefix.snap"), os.path.join(work, "Prefix.lean")])
pieces = sorted(f for f in os.listdir(work) if re.fullmatch(r"P\d+\.lean", f))
for p in pieces:
    run(p[:-5], ["--incr-load", os.path.join(work, "Prefix.snap"), "-o", os.path.join(work, p[:-5] + ".olean"), os.path.join(work, p)], quiet=True)
run("final", opts + ["-Dcut.auto=use", "--incr-load", os.path.join(work, "Prefix.snap"), "-o", os.path.join(work, "Final.olean"), "-i", os.path.join(work, "Final.ilean"), src])
chk = os.path.join(work, "Check.lean"); open(chk, "w").write(open(src).read() + f"\n#print axioms {decl}\n")
run("check", opts + ["-Dcut.auto=use", "--incr-load", os.path.join(work, "Prefix.snap"), chk])
ps = [r for r in rows if re.fullmatch(r"P\d+", r[0])]
for l, w, m, rc in rows:
    if not re.fullmatch(r"P\d+", l): print(f"{l:7s} {w:6.2f} s {m:6.0f} MB  exit {rc}")
if ps: print(f"pieces {len(ps)}: wall sum {sum(r[1] for r in ps):.2f} s, max {max(r[1] for r in ps):.2f} s, peak RSS max {max(r[2] for r in ps):.0f} MB, failed {sum(1 for r in ps if r[3])}")
