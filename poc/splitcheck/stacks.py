#!/usr/bin/env python3
"""UNTRUSTED (observes only). Where a long stage spends its time: a poor man's profiler.

    stacks.py sample --out FILE [--every 60] [--stop-at EPOCH] [--names frugal,lean,...]
    stacks.py report FILE [--top 25]

`sample` picks, every `--every` seconds, the process among `--names` that used the most CPU since the last look,
takes its main thread's call stack with gdb (attached for about a second; root), and appends one line per sample.
It stops at `--stop-at` (a relay leg passes its freeze time minus a margin: CRIU also attaches to the processes,
and two tracers cannot share one). `report` counts, over all samples, how often each function is on the stack
(inclusive) and on top (self), so a slowdown shows as a function that is on the stack in most samples.
"""
import argparse
import collections
import os
import re
import subprocess
import sys
import time

FRAME = re.compile(r"^#\d+\s+(?:0x[0-9a-f]+ in )?([^\s(]+)")


def cpu_ticks(pid):
    try:
        f = open(f"/proc/{pid}/stat").read().rsplit(")", 1)[1].split()
        return int(f[11]) + int(f[12])
    except (OSError, IndexError, ValueError):
        return None


def comm(pid):
    try:
        return open(f"/proc/{pid}/comm").read().strip()
    except OSError:
        return None


def sample(out, every, stop_at, names):
    last = {}
    while stop_at is None or time.time() < stop_at:
        busiest, best = None, -1
        for d in os.listdir("/proc"):
            if not d.isdigit():
                continue
            pid = int(d)
            c = comm(pid)
            if c is None or c not in names:
                continue
            t = cpu_ticks(pid)
            if t is None:
                continue
            used = t - last.get(pid, 0)
            last[pid] = t
            if used > best:
                busiest, best = pid, used
        if busiest is not None and best > 0:
            try:
                r = subprocess.run(["sudo", "timeout", "30", "gdb", "-p", str(busiest), "-batch", "-nx",
                                    "-ex", "set pagination off", "-ex", "bt 40"],
                                   capture_output=True, text=True, timeout=45)
                frames = [m.group(1) for line in r.stdout.splitlines() if (m := FRAME.match(line))]
            except (subprocess.TimeoutExpired, OSError):
                frames = []
            if frames:
                with open(out, "a") as f:
                    f.write(f"{int(time.time())} {busiest} {comm(busiest)} | " + " ; ".join(frames) + "\n")
        time.sleep(every)


def report(path, top):
    incl, self_, n = collections.Counter(), collections.Counter(), 0
    for line in open(path):
        if " | " not in line:
            continue
        frames = line.split(" | ", 1)[1].strip().split(" ; ")
        n += 1
        self_[frames[0]] += 1
        for f in set(frames):
            incl[f] += 1
    print(f"{n} samples")
    print("on the stack (share of samples):")
    for f, k in incl.most_common(top):
        print(f"  {100 * k / n:5.1f}%  {f}")
    print("on top:")
    for f, k in self_.most_common(top // 2):
        print(f"  {100 * k / n:5.1f}%  {f}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["sample", "report"])
    ap.add_argument("file", nargs="?")
    ap.add_argument("--out")
    ap.add_argument("--every", type=float, default=60)
    ap.add_argument("--stop-at", type=float)
    ap.add_argument("--names", default="frugal,lean,lean4export,nanoda_bin,nanoda_hints")
    ap.add_argument("--top", type=int, default=25)
    a = ap.parse_args()
    if a.cmd == "sample":
        sample(a.out, a.every, a.stop_at, set(a.names.split(",")))
    else:
        if not a.file or not os.path.exists(a.file):
            sys.exit(0)
        report(a.file, a.top)
