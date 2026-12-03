#!/usr/bin/env python3
"""Run the frugal front end on one file until it is done, restarting it while it exits with 75.

    run.py <label> <cwd> <file.lean> <out.olean> <Module> [NAME=VALUE ...]     (NAME=VALUE: FRUGAL_* settings)

Prints one line: processes, total seconds, the largest peak RSS and the largest peak memory footprint of any
process (macOS `/usr/bin/time -l`: RSS counts mapped files such as the imported modules; the footprint is the
process's own memory), the last `frugal:` line, and error lines if any."""
import os, re, subprocess, sys, time
label, cwd, src, out, mod = sys.argv[1:6]
here = os.path.dirname(os.path.abspath(__file__))  # run after `. tests/env.sh` (pinned toolchain)
exe = os.path.join(here, "..", ".lake", "build", "bin", "frugal")
env = dict(os.environ)
env.update(dict(a.split("=", 1) for a in sys.argv[6:]))
for f in os.listdir(cwd):
    if f.startswith(os.path.basename(out) + ".state"): os.remove(os.path.join(cwd, f))
t0, rc, procs, rss, foot, said, errs, link_bytes = time.time(), 75, 0, 0, 0, "", [], 0
while rc == 75:
    p = subprocess.run(["/usr/bin/time", "-l", exe, src, "-o", out, "--module", mod], cwd=cwd, env=env, capture_output=True, text=True, errors="replace")
    rc = p.returncode; procs += 1
    m = re.search(r"(\d+)\s+maximum resident set size", p.stderr); rss = max(rss, int(m.group(1)) if m else 0)
    m = re.search(r"(\d+)\s+peak memory footprint", p.stderr); foot = max(foot, int(m.group(1)) if m else 0)
    lines = p.stderr.splitlines()
    said = ([l for l in lines if l.startswith("frugal:")] or [""])[-1]
    errs += [l[:200] for l in lines if "error" in l.lower() or "panic" in l.lower() or "failed" in l.lower()][:4]
    link_bytes += sum(os.path.getsize(os.path.join(cwd, f)) for f in os.listdir(cwd) if re.fullmatch(re.escape(os.path.basename(out)) + r"\.state\.\d+", f)) if rc == 75 else 0
    if procs > 400: break
size = os.path.getsize(os.path.join(cwd, out)) if os.path.exists(os.path.join(cwd, out)) else 0
print(f"{label:28s} exit {rc} procs {procs:3d}  {time.time() - t0:7.1f} s  rss {rss / 2**20:6.0f} MB  own {foot / 2**20:6.0f} MB  olean {size / 1e6:6.2f} MB  | {said}")
for e in errs[:6]: print("     ", e)
