"""_memgate.py — start a memory-heavy process beside others only when the runner has memory for it.

On a 16 GB hosted runner with swap, processes that together need more than its memory do not fail cleanly: they thrash until the runner is lost, and the job's
own telemetry steps never run. 2026-11-23/24: two isnad sweep runs of the same 400 NavierStokesEuler modules lost the runner in "Tag the part" (exit 143, then
"lost communication") with three tagger batches at once, most likely for memory; no reading survived. A fixed concurrency of 1 would make every run slower to
spare the few heavy ones.

A Gate runs up to `jobs` at a time. One process starts whenever none is running, so the work always moves. Another starts beside running ones only `stagger`
seconds after the last start (a process loads its imports first) and while MemAvailable is at least `floor_mb`. Each start is printed to stderr with the memory
it saw, so a runner that is lost leaves that much in the live log. Where /proc/meminfo is missing (not Linux) only `jobs` counts.

Used by scripts/isnad.py (tagger batches) and scripts/ci/axioms_check.py (runs of tengoku-axioms, each importing the whole tree). TENGOKU_MEM_FLOOR_MB and
TENGOKU_MEM_STAGGER change the defaults (the tests set the stagger to 0).
"""

from __future__ import annotations

import contextlib
import os
import re
import sys
import threading
import time
from collections.abc import Iterator
from pathlib import Path

FLOOR_MB = int(os.environ.get("TENGOKU_MEM_FLOOR_MB", str(6 * 1024)))
STAGGER = float(os.environ.get("TENGOKU_MEM_STAGGER", "45"))
POLL = 5.0
MEMINFO = Path("/proc/meminfo")


def _meminfo_kb() -> dict[str, int] | None:
    try:
        text = MEMINFO.read_text(encoding="utf-8")
    except OSError:
        return None
    return {k: int(v) for k, v in re.findall(r"^(\w+):\s+(\d+) kB", text, re.M)}


def mem_available_mb() -> int | None:
    """MemAvailable in MB; None where /proc/meminfo is missing or does not say"""
    kb = _meminfo_kb()
    return None if kb is None or "MemAvailable" not in kb else kb["MemAvailable"] // 1024


def swap_used_mb() -> int | None:
    """swap in use in MB (SwapTotal - SwapFree); None where /proc/meminfo is missing or does not say"""
    kb = _meminfo_kb()
    if kb is None or "SwapTotal" not in kb or "SwapFree" not in kb:
        return None
    return (kb["SwapTotal"] - kb["SwapFree"]) // 1024


class Gate:
    """`with gate.slot("what starts"):` around each memory-heavy process; safe to share between threads"""

    def __init__(self, jobs: int, floor_mb: int | None = None, stagger: float | None = None, poll: float | None = None) -> None:
        self.jobs = max(1, jobs)
        self.floor_mb = FLOOR_MB if floor_mb is None else floor_mb
        self.stagger = STAGGER if stagger is None else stagger
        self.poll = POLL if poll is None else poll
        self.running = 0
        self._last = float("-inf")
        self._cond = threading.Condition()

    def _room(self) -> tuple[bool, int | None]:
        if self.running >= self.jobs:
            return False, None
        if self.running == 0:
            return True, mem_available_mb()
        if time.monotonic() - self._last < self.stagger:
            return False, None
        avail = mem_available_mb()
        return avail is None or avail >= self.floor_mb, avail

    @contextlib.contextmanager
    def slot(self, label: str) -> Iterator[None]:
        with self._cond:
            while True:
                ok, avail = self._room()
                if ok:
                    break
                self._cond.wait(timeout=self.poll)
            self.running += 1
            self._last = time.monotonic()
            running = self.running
        swap = swap_used_mb()
        print(
            f"{label} starts ({running} running, {'?' if avail is None else avail} MB available, {'?' if swap is None else swap} MB of swap in use)",
            file=sys.stderr,
            flush=True,
        )
        try:
            yield
        finally:
            with self._cond:
                self.running -= 1
                self._cond.notify_all()
