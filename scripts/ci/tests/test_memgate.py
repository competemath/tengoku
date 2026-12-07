"""_memgate.py: a memory-heavy process starts beside others only when the runner has memory for it (2026-11-23/24: two isnad sweep runs lost the runner with
three tagger batches at once). Against a stand-in for the runner's memory and real threads."""

from __future__ import annotations

import contextlib
import io
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import _memgate  # noqa: E402


class Gate(unittest.TestCase):
    def run_all(self, gate: _memgate.Gate, n: int, hold: float = 0.05, avail=None) -> tuple[int, list[float], str]:
        """n threads each take a slot for `hold` seconds; returns (most at once, start times, what was printed)"""
        lock, state, starts, err = threading.Lock(), {"now": 0, "most": 0}, [], io.StringIO()

        def work(k: int) -> None:
            with gate.slot(f"job {k}"):
                with lock:
                    state["now"] += 1
                    state["most"] = max(state["most"], state["now"])
                    starts.append(time.monotonic())
                time.sleep(hold)
                with lock:
                    state["now"] -= 1

        memory = avail if callable(avail) else (lambda: avail)
        with (
            mock.patch.object(_memgate, "mem_available_mb", memory),
            mock.patch.object(_memgate, "swap_used_mb", lambda: 7),
            contextlib.redirect_stderr(err),
        ):
            threads = [threading.Thread(target=work, args=(k,)) for k in range(n)]
            for t in threads:
                t.start()
            for t in threads:
                t.join(timeout=10)
        self.assertFalse(any(t.is_alive() for t in threads), "a slot was never given")
        return state["most"], sorted(starts), err.getvalue()

    def test_never_more_than_jobs(self):
        self.assertEqual(self.run_all(_memgate.Gate(3, stagger=0, poll=0.01), 8)[0], 3)
        self.assertEqual(self.run_all(_memgate.Gate(1, stagger=0, poll=0.01), 4)[0], 1)
        self.assertEqual(_memgate.Gate(0).jobs, 1)

    def test_short_of_memory_one_at_a_time_and_never_none(self):
        gate = _memgate.Gate(3, floor_mb=1000, stagger=0, poll=0.01)
        self.assertEqual(self.run_all(gate, 5, avail=999)[0], 1)
        self.assertEqual(self.run_all(_memgate.Gate(3, floor_mb=1000, stagger=0, poll=0.01), 6, avail=1000)[0], 3)
        self.assertEqual(
            self.run_all(_memgate.Gate(3, floor_mb=1000, stagger=0, poll=0.01), 6, avail=None)[0], 3
        )  # not Linux: only jobs counts

    def test_memory_that_comes_back_lets_the_next_one_start(self):
        readings = iter([500] * 3 + [5000] * 1000)
        most = self.run_all(_memgate.Gate(2, floor_mb=1000, stagger=0, poll=0.01), 4, hold=0.1, avail=lambda: next(readings))[0]
        self.assertEqual(most, 2)

    def test_a_start_beside_others_waits_for_the_stagger(self):
        _, starts, _ = self.run_all(_memgate.Gate(3, stagger=0.1, poll=0.01), 3, hold=0.4)
        gaps = [b - a for a, b in zip(starts, starts[1:])]
        self.assertTrue(all(g >= 0.09 for g in gaps), gaps)

    def test_each_start_is_printed_with_the_memory_it_saw(self):
        _, _, err = self.run_all(_memgate.Gate(2, stagger=0, poll=0.01), 2, avail=9000)
        lines = sorted(err.splitlines())
        self.assertEqual(len(lines), 2, err)
        self.assertRegex(lines[0], r"^job \d starts \([12] running, 9000 MB available, 7 MB of swap in use\)$")
        _, _, err = self.run_all(_memgate.Gate(1), 1, avail=None)
        self.assertIn("? MB available", err)


class Meminfo(unittest.TestCase):
    def test_it_reads_available_memory_and_swap_in_use(self):
        with tempfile.TemporaryDirectory() as d:
            f = Path(d, "meminfo")
            f.write_text(
                "MemTotal:       16384000 kB\nMemAvailable:    6291456 kB\nSwapTotal:      41943040 kB\nSwapFree:       40894464 kB\n"
            )
            with mock.patch.object(_memgate, "MEMINFO", f):
                self.assertEqual((_memgate.mem_available_mb(), _memgate.swap_used_mb()), (6144, 1024))
            f.write_text("MemTotal:       16384000 kB\n")
            with mock.patch.object(_memgate, "MEMINFO", f):
                self.assertEqual((_memgate.mem_available_mb(), _memgate.swap_used_mb()), (None, None))
            with mock.patch.object(_memgate, "MEMINFO", Path(d, "none")):
                self.assertEqual((_memgate.mem_available_mb(), _memgate.swap_used_mb()), (None, None))


if __name__ == "__main__":
    unittest.main()
