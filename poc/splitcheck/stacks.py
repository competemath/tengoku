#!/usr/bin/env python3
"""UNTRUSTED (observes only). Where a long stage spends its time: a poor man's profiler.

    stacks.py sample --out FILE [--every 60] [--stop-at EPOCH] [--names frugal,lean,...]
    stacks.py report FILE [--top 25]

`sample` picks, every `--every` seconds, the process among `--names` that used the most CPU since the last look,
takes the call stack of its busiest thread (Lean may elaborate on worker threads) with gdb (attached for about a second; root), and appends one line per sample.
It stops at `--stop-at` (a relay leg passes its freeze time minus a margin: CRIU also attaches to the processes,
and two tracers cannot share one). `report` counts, over all samples, how often each function is on the stack
(inclusive) and on top (self), so a slowdown shows as a function that is on the stack in most samples.

A frame gdb cannot name is kept as its address, and the process's memory map is saved once per process
(FILE.maps.<pid>). `report` then names such frames itself from the mapped file's symbol table (addr2line), and says
which files have no symbol table at all, so an unnamed profile explains itself instead of showing "??".
"""
import argparse
import collections
import os
import re
import subprocess
import sys
import time

FRAME = re.compile(r"^#\d+\s+(?:(0x[0-9a-f]+) in )?([^\s(]+)")


def frame_names(text):
    """gdb's frames, innermost first; a frame without a name is kept as its address."""
    out = []
    for line in text.splitlines():
        m = FRAME.match(line)
        if m:
            out.append(m.group(1) if m.group(2) == "??" and m.group(1) else m.group(2))
    return out


def thread_stacks(text):
    """{LWP: gdb's text for that thread} from `thread apply all bt`."""
    out, cur = {}, None
    for line in text.splitlines():
        m = re.match(r"^Thread \d+ \(.*?LWP (\d+)\)", line)
        if m:
            cur = int(m.group(1))
            out[cur] = ""
        elif cur is not None:
            out[cur] += line + "\n"
    return out


def task_ticks(pid):
    """{thread id: CPU ticks} of one process."""
    out = {}
    try:
        for tid in os.listdir(f"/proc/{pid}/task"):
            t = cpu_ticks(pid, tid)
            if t is not None:
                out[int(tid)] = t
    except OSError:
        pass
    return out


def cpu_ticks(pid, tid=None):
    try:
        f = open(f"/proc/{pid}/task/{tid}/stat" if tid else f"/proc/{pid}/stat").read().rsplit(")", 1)[1].split()
        return int(f[11]) + int(f[12])
    except (OSError, IndexError, ValueError):
        return None


def comm(pid):
    try:
        return open(f"/proc/{pid}/comm").read().strip()
    except OSError:
        return None


def sample(out, every, stop_at, names):
    last, last_tasks = {}, {}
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
            now = task_ticks(busiest)
            before = last_tasks.get(busiest, {})
            last_tasks[busiest] = now
            tid = max(now, key=lambda k: now[k] - before.get(k, 0), default=busiest)
            try:
                r = subprocess.run(["sudo", "timeout", "30", "gdb", "-p", str(busiest), "-batch", "-nx",
                                    "-ex", "set pagination off", "-ex", "thread apply all bt 40"],
                                   capture_output=True, text=True, timeout=45)
                stacks = thread_stacks(r.stdout)
                frames = frame_names(stacks.get(tid) or next(iter(stacks.values()), r.stdout))
            except (subprocess.TimeoutExpired, OSError):
                frames = []
            if frames and any(f.startswith("0x") for f in frames) and not os.path.exists(f"{out}.maps.{busiest}"):
                try:
                    maps = subprocess.run(["sudo", "cat", f"/proc/{busiest}/maps"], capture_output=True, text=True,
                                          timeout=30).stdout
                    open(f"{out}.maps.{busiest}", "w").write(maps)
                except (subprocess.TimeoutExpired, OSError):
                    pass
            if frames:
                with open(out, "a") as f:
                    f.write(f"{int(time.time())} {busiest} {comm(busiest)} t{tid} | " + " ; ".join(frames) + "\n")
        time.sleep(every)


def load_maps(path, pid):
    """(start, end, file offset, file) of each file-backed mapping of a sampled process."""
    out = []
    try:
        for line in open(f"{path}.maps.{pid}"):
            f = line.split()
            if len(f) >= 6 and f[5].startswith("/"):
                a, b = (int(x, 16) for x in f[0].split("-"))
                out.append((a, b, int(f[2], 16), f[5]))
    except OSError:
        pass
    return out


def load_offsets(file):
    """(file offset, virtual address) of each loadable segment, from the ELF program headers."""
    try:
        r = subprocess.run(["readelf", "-lW", file], capture_output=True, text=True, timeout=60).stdout
    except (subprocess.TimeoutExpired, OSError):
        return []
    segs = []
    for line in r.splitlines():
        f = line.split()
        if f and f[0] == "LOAD":
            segs.append((int(f[1], 16), int(f[2], 16), int(f[4], 16)))   # offset, vaddr, file size
    return segs


class Namer:
    """Names an address of a sampled process from the symbol table of the file mapped there."""

    def __init__(self, path):
        self.path, self.maps, self.segs, self.cache, self.nosym = path, {}, {}, {}, set()

    def name(self, pid, addr):
        if pid not in self.maps:
            self.maps[pid] = load_maps(self.path, pid)
        for a, b, off, file in self.maps[pid]:
            if a <= addr < b:
                foff = addr - a + off
                if file not in self.segs:
                    self.segs[file] = load_offsets(file)
                vaddr = next((v + foff - o for o, v, sz in self.segs[file] if o <= foff < o + sz), foff)
                key = (file, vaddr)
                if key not in self.cache:
                    try:
                        r = subprocess.run(["addr2line", "-f", "-C", "-e", file, hex(vaddr)], capture_output=True,
                                           text=True, timeout=60).stdout.split("\n")[0].strip()
                    except (subprocess.TimeoutExpired, OSError):
                        r = ""
                    if not r or r == "??":
                        self.nosym.add(file)
                        r = f"?? in {os.path.basename(file)}"
                    self.cache[key] = r
                return self.cache[key]
        if not self.maps[pid]:
            return "?? (no memory map saved)"
        return "?? (not in a mapped file: generated code or stack)"

    def explain(self):
        for file in sorted(self.nosym):
            try:
                s = subprocess.run(["readelf", "-SW", file], capture_output=True, text=True, timeout=60).stdout
                has = ".symtab" in s
            except (subprocess.TimeoutExpired, OSError):
                has = None
            print(f"unnamed addresses in {file}: symbol table {'present' if has else 'absent (stripped)' if has is False else 'unknown'}")


def report(path, top):
    incl, self_, n = collections.Counter(), collections.Counter(), 0
    namer = Namer(path)
    for line in open(path):
        if " | " not in line:
            continue
        head = line.split(" | ", 1)[0].split()
        pid = int(head[1]) if len(head) > 1 and head[1].isdigit() else None
        frames = line.split(" | ", 1)[1].strip().split(" ; ")
        frames = [namer.name(pid, int(f, 16)) if f.startswith("0x") and pid else f for f in frames]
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
    namer.explain()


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
