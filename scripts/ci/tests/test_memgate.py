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
    def run_all(self, gate: _memgate.Gate, n: int, hold: float = 0.05, avail=None, swap=7, psi=None) -> tuple[int, list[float], str]:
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

        def reading(v):
            return v if callable(v) else (lambda: v)

        with (
            mock.patch.object(_memgate, "mem_available_mb", reading(avail)),
            mock.patch.object(_memgate, "swap_used_mb", reading(swap)),
            mock.patch.object(_memgate, "pressure", reading(psi)),
            contextlib.redirect_stderr(err),
        ):
            # daemons and one deadline for all of them: a gate that never opens fails the test, it does not hang the suite
            threads = [threading.Thread(target=work, args=(k,), daemon=True) for k in range(n)]
            for t in threads:
                t.start()
            deadline = time.monotonic() + 10
            for t in threads:
                t.join(timeout=max(0.0, deadline - time.monotonic()))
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

    def test_under_memory_pressure_one_at_a_time(self):
        def gate():
            return _memgate.Gate(3, floor_mb=1000, stagger=0, poll=0.01, pressure_max=5)

        self.assertEqual(self.run_all(gate(), 5, avail=9000, psi=5.0)[0], 1)
        self.assertEqual(self.run_all(gate(), 6, avail=9000, psi=4.9)[0], 3)

    def test_with_deep_swap_one_at_a_time(self):
        def gate():
            return _memgate.Gate(3, floor_mb=1000, stagger=0, poll=0.01, pressure_max=5, swap_max_mb=4096)

        self.assertEqual(self.run_all(gate(), 5, avail=9000, swap=4096, psi=0.0)[0], 1)
        self.assertEqual(self.run_all(gate(), 6, avail=9000, swap=4095, psi=0.0)[0], 3)
        self.assertEqual(self.run_all(gate(), 6, avail=9000, swap=None, psi=None)[0], 3)  # not Linux: only jobs counts

    def test_the_readings_that_let_batch_13_start_on_2026_12_07_now_hold_it(self):
        # run 47828349201 at 13:58:07: "batch 13/16 starts (3 running, 7674 MB available, 29910 MB of swap in use)", memory pressure 0.76% a few seconds before:
        # MemAvailable alone let it start, and the runner filled its 40 GB of swap four minutes later
        gate = _memgate.Gate(3, stagger=0, poll=0.01)
        self.assertGreaterEqual(7674, gate.floor_mb)
        self.assertEqual(self.run_all(gate, 4, avail=7674, swap=29910, psi=0.76)[0], 1)

    def test_a_start_beside_others_waits_for_the_stagger(self):
        _, starts, _ = self.run_all(_memgate.Gate(3, stagger=0.1, poll=0.01), 3, hold=0.4)
        gaps = [b - a for a, b in zip(starts, starts[1:])]
        self.assertTrue(all(g >= 0.09 for g in gaps), gaps)

    def test_each_start_is_printed_with_the_memory_it_saw(self):
        _, _, err = self.run_all(_memgate.Gate(2, stagger=0, poll=0.01), 2, avail=9000, psi=0.5)
        lines = sorted(err.splitlines())
        self.assertEqual(len(lines), 2, err)
        self.assertRegex(lines[0], r"^job \d starts \([12] running, 9000 MB available, 7 MB of swap in use, memory pressure 0.5%\)$")
        _, _, err = self.run_all(_memgate.Gate(1), 1, avail=None, swap=None)
        self.assertIn("(1 running, ? available, ? of swap in use, memory pressure ?)", err)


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

    def test_it_reads_memory_pressure_as_the_larger_of_10_s_and_60_s(self):
        with tempfile.TemporaryDirectory() as d:
            f = Path(d, "memory")
            f.write_text("some avg10=0.76 avg60=12.40 avg300=3.10 total=1\nfull avg10=0.70 avg60=11.00 avg300=2.00 total=1\n")
            with mock.patch.object(_memgate, "PSI", f):
                self.assertEqual(_memgate.pressure(), 12.4)
            f.write_text("some avg10=35.06 avg60=20.00 avg300=3.10 total=1\n")
            with mock.patch.object(_memgate, "PSI", f):
                self.assertEqual(_memgate.pressure(), 35.06)
            f.write_text("full avg10=1.00 avg60=1.00 avg300=1.00 total=1\n")
            with mock.patch.object(_memgate, "PSI", f):
                self.assertIsNone(_memgate.pressure())
            with mock.patch.object(_memgate, "PSI", Path(d, "none")):
                self.assertIsNone(_memgate.pressure())


if __name__ == "__main__":
    unittest.main()
