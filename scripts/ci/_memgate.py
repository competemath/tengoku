"""_memgate.py — start a memory-heavy process beside others only when the runner has memory for it.

On a 16 GB hosted runner with swap, processes that together need more than its memory do not fail cleanly: they thrash until the runner is lost, and the job's
own telemetry steps never run. 2026-11-23/24: two isnad sweep runs of the same 400 NavierStokesEuler modules lost the runner in "Tag the part" (exit 143, then
"lost communication") with three tagger batches at once, most likely for memory; no reading survived. A fixed concurrency of 1 would make every run slower to
spare the few heavy ones.

A Gate runs up to `jobs` at a time. One process starts whenever none is running, so the work always moves. Another starts beside running ones only `stagger`
seconds after the last start (a process loads its imports first), and only while the runner is not short of memory:
  - MemAvailable is at least `floor_mb`;
  - memory pressure (/proc/pressure/memory, the share of the last 10 s and 60 s in which some task waited for memory) is below `pressure_max` %;
  - less than `swap_max_mb` of swap is in use. Swap stays in use while the processes pushed out to it run, even after the pressure passes, and is given back
    when they end: until then nothing starts beside them. 2026-12-07: MemAvailable alone let three more tagger batches start beside running ones with 30-39 GB
    of the 40 GB swap in use, and the runner was shut down (exit 143) when it filled. With this rule (run 47841708765, the same part) swap peaked at 14 GB, new
    starts waited 9 minutes, and swap fell to 0.4 GB as the heavy batches ended.
Each start is printed to stderr with what it saw, so a runner that is lost leaves that much in the live log. Where /proc does not say (not Linux), only `jobs`
counts.

Used by scripts/isnad.py (tagger batches) and scripts/ci/axioms_check.py (runs of tengoku-axioms, each importing the whole tree). TENGOKU_MEM_FLOOR_MB,
TENGOKU_MEM_PRESSURE_MAX, TENGOKU_MEM_SWAP_MAX_MB and TENGOKU_MEM_STAGGER change the defaults (the tests set the stagger to 0).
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
PRESSURE_MAX = float(os.environ.get("TENGOKU_MEM_PRESSURE_MAX", "5"))
SWAP_MAX_MB = int(os.environ.get("TENGOKU_MEM_SWAP_MAX_MB", str(4 * 1024)))
STAGGER = float(os.environ.get("TENGOKU_MEM_STAGGER", "45"))
POLL = 5.0
MEMINFO = Path("/proc/meminfo")
PSI = Path("/proc/pressure/memory")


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


def pressure() -> float | None:
    """memory pressure in %: the larger of `some` avg10 and avg60 (a quiet 10 s inside a thrashing minute does not count as calm); None where the kernel does not say"""
    try:
        text = PSI.read_text(encoding="utf-8")
    except OSError:
        return None
    m = re.search(r"^some avg10=([\d.]+) avg60=([\d.]+)", text, re.M)
    return None if m is None else max(float(m.group(1)), float(m.group(2)))


class State:
    """what the runner's memory looked like when a start was decided (None: /proc does not say)"""

    def __init__(self, avail: int | None = None, swap: int | None = None, psi: float | None = None) -> None:
        self.avail, self.swap, self.psi = avail, swap, psi

    @classmethod
    def read(cls) -> State:
        return cls(mem_available_mb(), swap_used_mb(), pressure())

    def __str__(self) -> str:
        def shown(v: object, unit: str) -> str:
            return "?" if v is None else f"{v}{unit}"

        return f"{shown(self.avail, ' MB')} available, {shown(self.swap, ' MB')} of swap in use, memory pressure {shown(self.psi, '%')}"


class Gate:
    """`with gate.slot("what starts"):` around each memory-heavy process; safe to share between threads"""

    def __init__(
        self,
        jobs: int,
        floor_mb: int | None = None,
        stagger: float | None = None,
        poll: float | None = None,
        pressure_max: float | None = None,
        swap_max_mb: int | None = None,
    ) -> None:
        self.jobs = max(1, jobs)
        self.floor_mb = FLOOR_MB if floor_mb is None else floor_mb
        self.pressure_max = PRESSURE_MAX if pressure_max is None else pressure_max
        self.swap_max_mb = SWAP_MAX_MB if swap_max_mb is None else swap_max_mb
        self.stagger = STAGGER if stagger is None else stagger
        self.poll = POLL if poll is None else poll
        self.running = 0
        self._last = float("-inf")
        self._cond = threading.Condition()

    def _room(self) -> tuple[bool, State | None]:
        if self.running >= self.jobs:
            return False, None
        if self.running == 0:
            return True, State.read()
        if time.monotonic() - self._last < self.stagger:
            return False, None
        st = State.read()
        short = (
            (st.avail is not None and st.avail < self.floor_mb)
            or (st.psi is not None and st.psi >= self.pressure_max)
            or (st.swap is not None and st.swap >= self.swap_max_mb)
        )
        return not short, st

    @contextlib.contextmanager
    def slot(self, label: str) -> Iterator[None]:
        with self._cond:
            while True:
                ok, st = self._room()
                if ok:
                    break
                self._cond.wait(timeout=self.poll)
            self.running += 1
            self._last = time.monotonic()
            running = self.running
        print(f"{label} starts ({running} running, {st})", file=sys.stderr, flush=True)
        try:
            yield
        finally:
            with self._cond:
                self.running -= 1
                self._cond.notify_all()
