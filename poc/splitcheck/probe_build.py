#!/usr/bin/env python3
"""Build named modules of any Lake project and record what every compiler process cost.

    probe_build.py --dir PROJECT --targets Mod.A,Mod.B --out DIR [--minutes 290]

For each `lean` process that runs (one per module): the module, how long it ran, its peak memory, and its memory
every ten seconds, so one can see whether a module's memory climbs steadily as its declarations go by (a module
that is too big as a whole, which can be cut between declarations) or jumps on one declaration (one that is too
big by itself). Results are appended as the build goes (processes.jsonl), so a build that is cut off still leaves
what it measured. Linux only; measurement only: nothing here is trusted or changes what is built.
"""
import argparse
import json
import os
import subprocess
import sys
import time


def lean_processes():
    out = {}
    for name in os.listdir("/proc"):
        if not name.isdigit():
            continue
        try:
            if open(f"/proc/{name}/comm").read().strip() not in ("lean", "frugal"):
                continue
            args = open(f"/proc/{name}/cmdline", "rb").read().decode(errors="replace").split("\0")
            rss = hwm = swap = anon = 0
            for line in open(f"/proc/{name}/status"):
                if line.startswith("VmRSS:"):
                    rss = int(line.split()[1]) * 1024
                elif line.startswith("VmHWM:"):
                    hwm = int(line.split()[1]) * 1024
                elif line.startswith("VmSwap:"):
                    swap = int(line.split()[1]) * 1024
                elif line.startswith("RssAnon:"):
                    anon = int(line.split()[1]) * 1024
            src = next((a for a in args if a.endswith(".lean")), "?")
            out[int(name)] = (src, rss, hwm, swap, anon)
        except OSError:
            pass
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--dir", required=True)
    ap.add_argument("--targets", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--minutes", type=float, default=290)
    args = ap.parse_args()
    os.makedirs(args.out, exist_ok=True)
    targets = [("+" + t) for t in args.targets.replace(",", " ").split()]
    cmd = ["lake", "build"] + targets
    env = dict(os.environ)
    log = open(os.path.join(args.out, "build.log"), "w")
    start = time.time()
    p = subprocess.Popen(cmd, cwd=args.dir, stdout=log, stderr=subprocess.STDOUT, env=env, start_new_session=True)
    live, done = {}, 0
    rows = open(os.path.join(args.out, "processes.jsonl"), "a")

    def close(pid, now):
        nonlocal done
        r = live.pop(pid)
        r["seconds"] = round(now - r.pop("t0"), 1)
        rows.write(json.dumps(r) + "\n")
        rows.flush()
        done += 1

    deadline = start + args.minutes * 60
    timed_out = False
    tick = 0
    while p.poll() is None:
        now = time.time()
        if now > deadline:
            timed_out = True
            os.killpg(p.pid, 9)
            break
        seen = lean_processes()
        for pid, (src, rss, hwm, swap, anon) in seen.items():
            r = live.setdefault(pid, {"module": os.path.relpath(src, args.dir) if src.startswith("/") else src, "t0": now, "started_at": round(now - start, 1), "peak_rss": 0, "peak_own": 0, "peak_swap": 0, "series": []})
            r["peak_rss"], r["peak_swap"], r["peak_own"] = max(r["peak_rss"], hwm, rss), max(r["peak_swap"], swap), max(r["peak_own"], anon)
            if tick % 5 == 0:
                r["series"].append([round(now - r["t0"]), round(rss / 1e6), round(anon / 1e6)])  # seconds since its start; MB in all; MB of its own (not mapped files)
        for pid in [x for x in live if x not in seen]:
            close(pid, now)
        tick += 1
        time.sleep(2)
    for pid in list(live):
        live[pid]["cut_off"] = timed_out
        close(pid, time.time())
    rows.close()
    all_rows = [json.loads(line) for line in open(os.path.join(args.out, "processes.jsonl"))]
    all_rows.sort(key=lambda r: -r["peak_rss"])
    summary = {
        "targets": targets, "exit": p.returncode, "timed_out": timed_out, "seconds": round(time.time() - start, 1), "compiler_processes": len(all_rows),
        "heaviest": [{"module": r["module"][-110:], "peak_rss_gb": round(r["peak_rss"] / 1e9, 2), "peak_own_gb": round(r.get("peak_own", 0) / 1e9, 2), "seconds": r["seconds"], "cut_off": r.get("cut_off", False)} for r in all_rows[:25]],
    }
    json.dump(summary, open(os.path.join(args.out, "summary.json"), "w"), indent=1)
    print(json.dumps({k: summary[k] for k in ("exit", "timed_out", "seconds", "compiler_processes")}))
    for r in summary["heaviest"][:12]:
        print(f"  {r['peak_rss_gb']:6.2f} GB in all, {r['peak_own_gb']:5.2f} GB its own  {r['seconds']:8.1f} s  {r['module']}")
    # the memory curve of the targets themselves: steady climb or one jump?
    for r in all_rows:
        if any(t.lstrip("+").replace(".", "/") in r["module"] for t in targets):
            s = r["series"]
            step = max(1, len(s) // 24)
            print("  curve", r["module"][-60:], "all:", [x[1] for x in s[::step]], "own:", [x[2] for x in s[::step] if len(x) > 2], "MB")


if __name__ == "__main__":
    main()
