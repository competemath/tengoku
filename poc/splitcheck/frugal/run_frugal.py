#!/usr/bin/env python3
"""Compile one Lean file with the frugal front end, segment after segment, and record what each segment cost.

    run_frugal.py --exe frugal --file F.lean --module M --out DIR [--cwd D] [--max-commands K] [--max-mb M] [--minutes T]

Each segment is a fresh process (frugal exits with 75 when it has saved its state and wants to be started again).
Writes DIR/frugal.json: per segment the seconds, the peak memory and the size of the state link it wrote; and the
sha256 of the compiled module at the end.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import time


def children(pid):
    try:
        return [int(x) for x in open(f"/proc/{pid}/task/{pid}/children").read().split()]
    except OSError:
        return []


def anon_file(pid):
    a = f = 0
    try:
        for line in open(f"/proc/{pid}/status"):
            if line.startswith("RssAnon:"):
                a = int(line.split()[1]) * 1024
            elif line.startswith("RssFile:"):
                f = int(line.split()[1]) * 1024
    except OSError:
        pass
    return a, f


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--exe", required=True)
    ap.add_argument("--file", required=True)
    ap.add_argument("--module", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--cwd")
    ap.add_argument("--setup", help="the module's setup file as Lake wrote it (then --module is not passed)")
    ap.add_argument("--max-commands", type=int, default=10**12)
    ap.add_argument("--max-mb", type=int, default=3000)
    ap.add_argument("--minutes", type=float, default=280)
    args = ap.parse_args()
    os.makedirs(args.out, exist_ok=True)
    olean, state = os.path.join(args.out, "module.olean"), os.path.join(args.out, "state")
    segs, start, rc = [], time.time(), 75
    while rc == 75 and time.time() - start < args.minutes * 60:
        t = time.time()
        env = dict(os.environ, FRUGAL_STATE=state, FRUGAL_MAX_MB=str(args.max_mb), FRUGAL_MAX_COMMANDS=str(args.max_commands))
        how = ["--setup", args.setup] if args.setup else ["--module", args.module]
        proc = subprocess.Popen(["/usr/bin/time", "-v", args.exe, args.file, "-o", olean] + how, cwd=args.cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, errors="replace")
        anon = filemapped = 0
        while proc.poll() is None:   # its own memory and its mapped files, separately (peak of each)
            for pid in children(proc.pid):
                a, f = anon_file(pid)
                anon, filemapped = max(anon, a), max(filemapped, f)
            time.sleep(0.5)
        out, err = proc.communicate()
        p = subprocess.CompletedProcess(proc.args, proc.returncode, out, err)
        rc = p.returncode
        rss = re.search(r"Maximum resident set size \(kbytes\): (\d+)", p.stderr)
        said = [line for line in p.stderr.splitlines() if line.startswith("frugal:")]
        errors = [line[:300] for line in p.stderr.splitlines() if "error" in line.lower() or "panic" in line.lower()][:5]
        n = len(segs) + 1
        link = f"{state}.{n}"
        segs.append({"segment": n, "exit": rc, "seconds": round(time.time() - t, 1), "peak_rss_bytes": int(rss.group(1)) * 1024 if rss else None,
                     "peak_own_bytes": anon, "peak_mapped_file_bytes": filemapped,
                     "link_bytes": os.path.getsize(link) if os.path.exists(link) else None, "said": said[-1] if said else None, "errors": errors})
        if n <= 20 or n % 50 == 0 or rc != 75:
            print(json.dumps(segs[-1]), flush=True)
    done = re.search(r"(\d+) commands", segs[-1]["said"] or "") if segs else None
    res = {
        "finished": rc == 0, "last_exit": rc, "segments": len(segs), "commands": int(done.group(1)) if done else None,
        "seconds": round(time.time() - start, 1),
        "peak_rss_bytes_max": max((s["peak_rss_bytes"] or 0) for s in segs) if segs else 0,
        "peak_own_bytes_max": max(s["peak_own_bytes"] for s in segs) if segs else 0,
        "link_bytes_total": sum((s["link_bytes"] or 0) for s in segs),
        "olean_bytes": os.path.getsize(olean) if os.path.exists(olean) else None,
        "olean_sha256": hashlib.sha256(open(olean, "rb").read()).hexdigest() if os.path.exists(olean) else None,
        "per_segment": segs,
    }
    json.dump(res, open(os.path.join(args.out, "frugal.json"), "w"), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k != "per_segment"}))


if __name__ == "__main__":
    main()
