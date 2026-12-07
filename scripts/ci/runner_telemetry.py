#!/usr/bin/env python3
"""What the runner looked like while a job ran: disk, memory, the biggest processes, and the kernel's out-of-memory kills.

The queue and the nightly have each died of the runner itself (no space left on the device, a process killed for memory) and each time the
cause had to be found by running probe jobs. This leaves the evidence behind in the job: a sample every TELEMETRY_INTERVAL seconds (default 20) in
telemetry.jsonl in the working directory, and a short summary for the job's page.

  runner_telemetry.py watch [--max N]   append a sample per interval until killed (or N samples)
  runner_telemetry.py beat [--max N]    print one line per minute (BEAT_INTERVAL) to stdout: started in the background INSIDE a long step, its lines go
                                        straight to that step's live log, which is all that is left when the runner itself is lost (the steps after it never run)
  runner_telemetry.py summary           print the summary of telemetry.jsonl as markdown; never fails (no samples: says so)

Memory pressure (/proc/pressure/memory, the share of the last 10 s in which some or all tasks waited for memory) tells a runner that is thrashing from one that
is only full: Lean maps .olean files, so a busy runner can show memory "available" in the page cache while every task waits to read it back.

No command takes a path: the file is the working directory's telemetry.jsonl.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

LOG = Path("telemetry.jsonl")
OOM = re.compile(r"out of memory|killed process|oom-kill", re.IGNORECASE)
GB = 1024**3


def meminfo() -> dict[str, int]:
    """/proc/meminfo in MB (empty where there is none: the sample then has no memory figures)."""
    try:
        text = Path("/proc/meminfo").read_text(encoding="utf-8")
    except OSError:
        return {}
    kb = {m.group(1): int(m.group(2)) for m in re.finditer(r"^(\w+):\s+(\d+) kB", text, re.M)}
    total, avail = kb.get("MemTotal", 0), kb.get("MemAvailable", 0)
    return {
        "mem_used_mb": (total - avail) // 1024,
        "mem_avail_mb": avail // 1024,
        "swap_used_mb": (kb.get("SwapTotal", 0) - kb.get("SwapFree", 0)) // 1024,
    }


PSI = Path("/proc/pressure/memory")


def pressure() -> dict[str, float]:
    """memory pressure over the last 10 s in %, `some` and `full` (empty where the kernel does not say)"""
    try:
        text = PSI.read_text(encoding="utf-8")
    except OSError:
        return {}
    out = {}
    for kind in ("some", "full"):
        m = re.search(rf"^{kind} avg10=([\d.]+)", text, re.M)
        if m:
            out[f"mem_{kind}_avg10"] = float(m.group(1))
    return out


def top_processes(n: int = 3) -> list[str]:
    """The n biggest processes by resident memory, as 'name=MB'."""
    r = subprocess.run(["ps", "-eo", "rss,comm"], capture_output=True, text=True, check=False)
    rows = []
    for line in r.stdout.splitlines()[1:]:
        rss, _, name = line.strip().partition(" ")
        if rss.isdigit():
            rows.append((int(rss), name.strip().rsplit("/", 1)[-1]))
    return [f"{name}={rss // 1024}" for rss, name in sorted(rows, reverse=True)[:n]]


def sample() -> dict:
    d = shutil.disk_usage("/")
    return {
        "t": int(time.time()),
        "disk_used_gb": round((d.total - d.free) / GB, 1),
        "disk_free_gb": round(d.free / GB, 1),
        **meminfo(),
        **pressure(),
        "top": top_processes(),
    }


def beat_line(s: dict) -> str:
    """one sample as one line of a step's log"""
    when = time.strftime("%H:%M:%S", time.gmtime(s["t"]))
    some, full = s.get("mem_some_avg10", "?"), s.get("mem_full_avg10", "?")
    return (
        f"runner {when}: {s.get('mem_avail_mb', '?')} MB available, {s.get('swap_used_mb', '?')} MB of swap in use, "
        f"memory pressure {some}% some / {full}% full (10 s), {s['disk_free_gb']} GB of disk free; biggest: {', '.join(s['top']) or '?'}"
    )


def beat(interval: float, limit: int | None) -> None:
    n = 0
    while limit is None or n < limit:
        print(beat_line(sample()), flush=True)
        n += 1
        if limit is None or n < limit:
            time.sleep(interval)


def oom_lines() -> list[str]:
    """The kernel's out-of-memory lines (the runner lets `sudo` read the ring buffer; elsewhere there are none)."""
    for cmd in (["sudo", "-n", "dmesg"], ["dmesg"]):
        try:
            r = subprocess.run(cmd, capture_output=True, text=True, timeout=15, check=False)
        except (OSError, subprocess.TimeoutExpired):
            continue
        if r.returncode == 0:
            return [ln.strip() for ln in r.stdout.splitlines() if OOM.search(ln)]
    return []


def watch(interval: float, limit: int | None) -> None:
    n = 0
    while limit is None or n < limit:
        with LOG.open("a", encoding="utf-8") as f:
            f.write(json.dumps(sample()) + "\n")
        n += 1
        if limit is None or n < limit:
            time.sleep(interval)


def summarize(rows: list[dict], oom: list[str]) -> str:
    """Markdown for the job's page: the extremes, and what was running when the disk was fullest."""
    if not rows:
        return "### Runner telemetry\n\nno samples were taken\n"
    minutes = max(0, (rows[-1]["t"] - rows[0]["t"]) // 60)
    fullest = min(rows, key=lambda r: r["disk_free_gb"])
    out = [
        "### Runner telemetry",
        "",
        f"{len(rows)} samples over {minutes} min",
        "",
        f"- disk: the most used was {max(r['disk_used_gb'] for r in rows)} GB, the least free {fullest['disk_free_gb']} GB (biggest then: {', '.join(fullest.get('top', [])) or 'unknown'})",
    ]
    if any("mem_used_mb" in r for r in rows):
        have = [r for r in rows if "mem_used_mb" in r]
        out.append(
            f"- memory: the most used was {max(r['mem_used_mb'] for r in have)} MB, the least available {min(r['mem_avail_mb'] for r in have)} MB, swap at most {max(r['swap_used_mb'] for r in have)} MB"
        )
    if any("mem_some_avg10" in r for r in rows):
        out.append(
            f"- memory pressure: at most {max(r.get('mem_some_avg10', 0.0) for r in rows)}% some, {max(r.get('mem_full_avg10', 0.0) for r in rows)}% full (10 s)"
        )
    out.append(f"- out-of-memory kills in the kernel log: {len(oom)}")
    out.extend(f"  - `{ln[:200]}`" for ln in oom[:3])
    return "\n".join(out) + "\n"


def read_rows() -> list[dict]:
    rows = []
    try:
        for ln in LOG.read_text(encoding="utf-8").splitlines():
            try:
                rows.append(json.loads(ln))
            except ValueError:
                continue  # a sample cut short by the job ending
    except OSError:
        pass
    return rows


def main(argv: list[str] | None = None) -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    w = sub.add_parser("watch")
    w.add_argument("--max", type=int, default=None, help="stop after this many samples")
    b = sub.add_parser("beat")
    b.add_argument("--max", type=int, default=None, help="stop after this many lines")
    sub.add_parser("summary")
    a = ap.parse_args(argv)
    if a.cmd == "watch":
        watch(float(os.environ.get("TELEMETRY_INTERVAL") or 20), a.max)
    elif a.cmd == "beat":
        beat(float(os.environ.get("BEAT_INTERVAL") or 60), a.max)
    else:
        sys.stdout.write(summarize(read_rows(), oom_lines()))


if __name__ == "__main__":
    main()
