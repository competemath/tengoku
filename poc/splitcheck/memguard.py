#!/usr/bin/env python3
"""UNTRUSTED helper. A job may run short of memory, but it must never take the machine down with it.

Why: on 12-03 two relay cases (bigfile 1e7, bigproof 1e7) each ran for hours and then starved their runner of
memory. GitHub lost the runner, nothing was saved, and the next leg began again from nothing. Under the relay
no memory group can be used (a frozen job must not have one in its process tree), and the kernel's own
out-of-memory killer acts too late: the runner's agent stops answering first.

So one watcher thread runs beside every stage. It reads how much memory the machine still has (free RAM plus
free disk-as-memory, from /proc/meminfo) twice a second:

  * when that falls below a floor and growing is allowed, it adds disk as extra memory, a chunk at a time, while
    the disk can spare it, so a stage that only needs more than RAM gets it without starting again;
  * when it can grow no more, it kills the stage's process group: the stage fails, the caller's next rung or
    retry takes over, and the machine and its agent live on.

Anything can use it: `Guard(pgid, work).start()` ... `.stop()` returns what happened. Linux only (no-op
elsewhere). Settings from the environment, each optional:
  MEMGUARD_FLOOR_MB      headroom kept for the machine itself (default 2048)
  MEMGUARD_GROW          0 to never add disk as memory (default 1)
  MEMGUARD_STEP_GB       chunk size (default 8)
  MEMGUARD_MAX_SWAP_GB   most disk-as-memory in all, counting what is already there
                         (default $RELAY_SWAP_GB, else 64; under the relay the disk must also hold the frozen job)
  MEMGUARD_KEEP_DISK_GB  disk always left free (default 12)
Chunks are files named swapfile-g<N> in `work`; whoever moves `work` elsewhere must leave them out.
"""
import os
import signal
import subprocess
import sys
import threading
import time


def meminfo():
    """(available RAM, free swap, total swap) in MB, or None where there is no /proc/meminfo."""
    try:
        vals = {}
        with open("/proc/meminfo") as f:
            for line in f:
                k, v = line.split(":", 1)
                vals[k] = int(v.split()[0]) // 1024
        return vals["MemAvailable"], vals.get("SwapFree", 0), vals.get("SwapTotal", 0)
    except (OSError, KeyError, ValueError):
        return None


def _env_num(name, default):
    try:
        return float(os.environ.get(name) or default)
    except ValueError:
        return float(default)


class Guard:
    def __init__(self, pgid, work, grow=True, every=0.5):
        self.pgid, self.work, self.every = pgid, work, every
        self.floor = _env_num("MEMGUARD_FLOOR_MB", 2048)
        self.grow = grow and os.environ.get("MEMGUARD_GROW", "1") != "0"
        self.step = _env_num("MEMGUARD_STEP_GB", 8)
        self.max_swap = _env_num("MEMGUARD_MAX_SWAP_GB", os.environ.get("RELAY_SWAP_GB") or 64)
        self.keep_disk = _env_num("MEMGUARD_KEEP_DISK_GB", 12)
        self.rec = {"min_headroom_mb": None, "grown_gb": 0, "grow_failed": None, "killed": False}
        self._halt = threading.Event()
        self._thread = None

    def start(self):
        if meminfo() is None:
            return self
        self._thread = threading.Thread(target=self._loop, daemon=True)
        self._thread.start()
        return self

    def stop(self):
        self._halt.set()
        if self._thread:
            self._thread.join(timeout=5)
        return dict(self.rec)

    def _add_chunk(self, swap_total_mb):
        """Add one chunk of disk as memory; returns GB added (0 if the disk or the limit says no)."""
        try:
            st = os.statvfs(self.work)
        except OSError:
            return 0
        free_gb = st.f_bavail * st.f_frsize / (1 << 30)
        gb = int(min(self.step, free_gb - self.keep_disk, self.max_swap - swap_total_mb / 1024))
        if gb < 2:
            return 0
        n = 0
        while os.path.exists(os.path.join(self.work, f"swapfile-g{n}")):
            n += 1
        path = os.path.join(self.work, f"swapfile-g{n}")
        cmds = [["sudo", "fallocate", "-l", f"{gb}G", path], ["sudo", "chmod", "600", path], ["sudo", "mkswap", path], ["sudo", "swapon", path]]
        for c in cmds:
            r = subprocess.run(c, capture_output=True, text=True)
            if r.returncode != 0:
                self.rec["grow_failed"] = (" ".join(c[:2]) + ": " + (r.stderr or r.stdout).strip())[:200]
                subprocess.run(["sudo", "rm", "-f", path], capture_output=True)
                return 0
        return gb

    def _loop(self):
        while not self._halt.wait(self.every):
            m = meminfo()
            if m is None:
                return
            avail, swap_free, swap_total = m
            head = avail + swap_free
            if self.rec["min_headroom_mb"] is None or head < self.rec["min_headroom_mb"]:
                self.rec["min_headroom_mb"] = head
            if head >= self.floor:
                continue
            if self.grow and self.rec["grow_failed"] is None:
                got = self._add_chunk(swap_total)
                if got:
                    self.rec["grown_gb"] += got
                    continue
                self.rec["grow_failed"] = self.rec["grow_failed"] or "no disk or limit left to grow into"
            try:
                os.killpg(self.pgid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass
            self.rec["killed"] = True
            self.rec["killed_at_headroom_mb"] = head
            return


HOG = """import sys, time
x, limit = [], int(sys.argv[1]) if len(sys.argv) > 1 else 1 << 40
while len(x) * 50 < limit:
    x.append(b"\\x01" * (50 << 20))  # written, so really held (a fresh zeroed buffer would not be)
    time.sleep(0.1)  # about 500 MB a second: faster than a compiler grows
print("hog done", len(x) * 50, "MB", flush=True)
"""


def selftest(mode, work):
    """Linux, with sudo. `grow`: a job needing RAM + 6 GB must finish, the guard adding disk as memory.
    `kill`: a job that never stops asking must be stopped while the machine still has the floor left.
    Prints one JSON line and exits non-zero on failure."""
    import json

    avail, _, _ = meminfo()
    if mode == "grow":
        os.environ.update(MEMGUARD_STEP_GB="4", MEMGUARD_MAX_SWAP_GB="16")
        p = subprocess.Popen([sys.executable, "-c", HOG, str(avail + 6 * 1024)], start_new_session=True)
        g = Guard(p.pid, work, grow=True).start()
        p.wait()
        r = g.stop()
        ok = p.returncode == 0 and r["grown_gb"] >= 4 and not r["killed"]
    else:
        p = subprocess.Popen([sys.executable, "-c", HOG], start_new_session=True)
        g = Guard(p.pid, work, grow=False).start()
        p.wait()
        r = g.stop()
        ok = r["killed"] and p.returncode == -9 and r["min_headroom_mb"] > g.floor / 4
    print(json.dumps({"selftest": mode, "ok": ok, "exit": p.returncode, "start_available_mb": avail, **r}), flush=True)
    return ok


if __name__ == "__main__":
    #   python3 memguard.py selftest grow|kill [WORKDIR]
    if len(sys.argv) >= 3 and sys.argv[1] == "selftest":
        sys.exit(0 if selftest(sys.argv[2], sys.argv[3] if len(sys.argv) > 3 else os.getcwd()) else 1)
