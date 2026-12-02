#!/usr/bin/env python3
"""Freeze a long job at the end of one runner's life and carry on with it on the next runner.

A free runner gives a job six hours. A compile or a kernel check that needs longer never finishes there, however
often it is started again. This wraps any command so that it can: the command and everything it started are
frozen by the operating system's own checkpoint tool (CRIU), written to disk, and thawed later, on another
machine, exactly where they stopped. The programs are not changed and do not know.

    relay.py start  --state DIR --leg-seconds S [--criu BIN] [--cwd D] -- command ...
    relay.py resume --state DIR --leg-seconds S [--criu BIN] [--cross try]
    relay.py fits   --state-file state.json [--cross try]      exit 0 if this machine may try to thaw the job

Runners do not all have the same processor, and a job frozen on one kind cannot simply be thawed on another:
the saved processor state has another layout, and code that chose its fast paths for the first processor may
use instructions the second does not have. Two answers, used together:

  * the job is started "processor-neutral": the C library is told not to use AVX-512 (GLIBC_TUNABLES), so what
    is frozen holds only state every runner has;
  * a leg on another kind of processor either leaves the frozen job for a later leg (--cross never, the default)
    or tries the thaw anyway without CRIU's processor check (--cross try). A thaw that is refused changes
    nothing: the frozen job stays as it is.

Everything the command reads or writes must live under DIR (or be the same bytes at the same path on every
runner, as the system and an installed Lean toolchain are): DIR is what travels between runners.

DIR/state.json says where the job stands:
    paused   frozen in DIR/img; `resume` continues it
    done     the command ended; its exit code is in the state and its output in DIR/out.log
    lost     it could not be frozen (or was killed); it has to be started again from nothing

Nothing here is trusted for a verdict. A frozen checker is the same unmodified checker; what it concludes is
recorded as before. What this adds to what must be believed is the storage the frozen state sits in between
runners, the same storage the receipts already sit in.
"""
import argparse
import json
import os
import subprocess
import sys
import time

HIGH_PID = 400000  # the job's processes get numbers no fresh machine is using, so they can have them back
NEUTRAL = "glibc.cpu.hwcaps=-AVX512F,-AVX512VL,-AVX512BW,-AVX512DQ,-AVX512CD,-AVX512_VBMI,-AVX512_VBMI2"


def sh(cmd):
    return subprocess.run(cmd, capture_output=True, text=True, errors="replace")


def machine():
    cpu = next((line.split(":", 1)[1].strip() for line in open("/proc/cpuinfo") if line.startswith("model name")), "?")
    mem = {line.split(":")[0]: int(line.split()[1]) * 1024 for line in open("/proc/meminfo") if line.split(":")[0] in ("MemTotal", "SwapTotal")}
    return {"cpu": cpu, "kernel": os.uname().release, "image": os.environ.get("ImageVersion"), "ram_bytes": mem["MemTotal"], "swap_bytes": mem["SwapTotal"]}


def tree(root):
    """The process `root` and everything under it."""
    parent = {}
    for name in os.listdir("/proc"):
        if name.isdigit():
            try:
                parent[int(name)] = int(open(f"/proc/{name}/stat").read().rsplit(")", 1)[1].split()[1])
            except OSError:
                pass
    out, grew = {root}, True
    while grew:
        more = {p for p, pp in parent.items() if pp in out} - out
        grew = bool(more)
        out |= more
    return sorted(p for p in out if p in parent)


def memory_of(pids):
    """Bytes in RAM and bytes in swap held by these processes."""
    ram = swap = 0
    for pid in pids:
        try:
            for line in open(f"/proc/{pid}/status"):
                if line.startswith("VmRSS:"):
                    ram += int(line.split()[1]) * 1024
                elif line.startswith("VmSwap:"):
                    swap += int(line.split()[1]) * 1024
        except OSError:
            pass
    return ram, swap


def dir_bytes(path):
    r = sh(["sudo", "du", "-sb", path])
    return int(r.stdout.split()[0]) if r.returncode == 0 else None


def tail(path, n=1500):
    r = sh(["sudo", "tail", "-c", str(n), path])
    return r.stdout


def add_swap(state, want_bytes):
    """A frozen job that was using disk as memory needs that much again before it can be thawed."""
    have = machine()["swap_bytes"]
    if want_bytes <= have:
        return 0
    free = os.statvfs(state).f_bavail * os.statvfs(state).f_frsize
    gb = int(min(want_bytes - have, free - (12 << 30)) / (1 << 30))
    path = os.path.join(state, "relay-swapfile")
    if gb < 1:
        return 0
    cmds = [["sudo", "fallocate", "-l", f"{gb}G", path], ["sudo", "chmod", "600", path], ["sudo", "mkswap", path], ["sudo", "swapon", path]]
    return gb if all(sh(c).returncode == 0 for c in cmds) else 0


def frozen_on(st):
    """The leg that froze the job as it now lies on disk."""
    return next((x for x in reversed(st["legs"]) if x.get("outcome") == "paused"), {})


class Job:
    def __init__(self, args):
        self.dir = os.path.abspath(args.state)
        self.criu = args.criu
        self.leg_seconds = args.leg_seconds
        self.grace = args.grace_seconds
        self.cross = args.cross
        self.path = os.path.join(self.dir, "state.json")
        self.exit_file = os.path.join(self.dir, "exit")
        self.img = os.path.join(self.dir, "img")
        self.st = json.load(open(self.path)) if os.path.exists(self.path) else {"status": "new", "legs": [], "ran_seconds": 0.0}

    def save(self):
        json.dump(self.st, open(self.path + ".tmp", "w"), indent=1)
        os.replace(self.path + ".tmp", self.path)

    def finish_leg(self, leg, status):
        self.st["status"] = status
        self.st["legs"].append(leg)
        self.st["ran_seconds"] = round(sum(x.get("ran_seconds", 0) for x in self.st["legs"]), 1)
        self.save()
        print(json.dumps({"status": status, "leg": len(self.st["legs"]), **{k: leg.get(k) for k in ("action", "outcome", "same_processor", "ran_seconds", "image_bytes", "freeze_seconds", "thaw_seconds")}}))

    def watch(self, pid, alive, leg):
        """Let the job run for this leg's time. Then freeze it, unless it has ended."""
        start = time.time()

        def ended():
            return os.path.exists(self.exit_file) or not alive()

        while time.time() - start < self.leg_seconds and not ended():
            time.sleep(0.5)
        if not ended():
            pids = tree(pid)
            leg["processes"] = len(pids)
            leg["ram_bytes"], leg["swap_bytes"] = memory_of(pids)
            leg["machine_swap_bytes"] = machine()["swap_bytes"]
            sh(["sudo", "rm", "-rf", self.img])
            os.makedirs(self.img)
            t = time.time()
            r = sh(["sudo", self.criu, "dump", "-t", str(pid), "-D", self.img, "-o", "dump.log", "-v2", "--manage-cgroups=ignore", "--cpu-cap=cpu", "--ghost-limit", str(1 << 30), "--file-locks"])
            leg["freeze_seconds"] = round(time.time() - t, 1)
            if r.returncode == 0:
                leg["ran_seconds"] = round(t - start, 1)
                leg["image_bytes"] = dir_bytes(self.img)
                leg["outcome"] = "paused"
                return self.finish_leg(leg, "paused")
            # It could not be frozen. It is still running: say why, and give it a last stretch to end by itself.
            leg["freeze_error"] = (r.stderr[-300:] + "\n" + tail(os.path.join(self.img, "dump.log"))).strip()
            grace_start = time.time()
            while time.time() - grace_start < self.grace and not ended():
                time.sleep(0.5)
        leg["ran_seconds"] = round(time.time() - start, 1)
        if os.path.exists(self.exit_file):
            self.st["exit"] = int(open(self.exit_file).read().strip() or -1)
            leg["outcome"] = "done"
            return self.finish_leg(leg, "done")
        if alive():
            for p in reversed(tree(pid)):
                sh(["sudo", "kill", "-9", str(p)])
        leg["outcome"] = "lost"
        return self.finish_leg(leg, "lost")

    def start(self, cmd, cwd):
        if self.st["status"] != "new":
            sys.exit(f"relay: {self.dir} already holds a job ({self.st['status']})")
        os.makedirs(self.dir, exist_ok=True)
        self.st["command"] = cmd
        self.save()
        leg = {"action": "start", "machine": machine()}
        sh(["sudo", "sh", "-c", f"echo {HIGH_PID} > /proc/sys/kernel/ns_last_pid"])
        # A small shell runs the command and writes down how it ended; the shell is frozen and thawed with it.
        wrapper = '"$@"; echo $? > "$RELAY_EXIT.tmp"; mv "$RELAY_EXIT.tmp" "$RELAY_EXIT"'
        env = dict(os.environ, RELAY_EXIT=self.exit_file, UV_USE_IO_URING="0", GLIBC_TUNABLES=NEUTRAL)
        out = open(os.path.join(self.dir, "out.log"), "ab")
        p = subprocess.Popen(["sh", "-c", wrapper, "relay"] + cmd, cwd=cwd, env=env, stdin=subprocess.DEVNULL, stdout=out, stderr=out, start_new_session=True)
        self.st["pid"] = p.pid
        self.save()
        self.watch(p.pid, lambda: p.poll() is None, leg)

    def resume(self):
        if self.st["status"] != "paused":
            sys.exit(f"relay: nothing to continue in {self.dir} ({self.st['status']})")
        pid = self.st["pid"]
        leg = {"action": "resume", "machine": machine()}
        last = frozen_on(self.st)
        same = last.get("machine", {}).get("cpu") == leg["machine"]["cpu"]
        leg["frozen_on"], leg["same_processor"] = last.get("machine", {}).get("cpu"), same
        if not same and self.cross != "try":
            leg["outcome"] = "left for another machine"
            return self.finish_leg(leg, "paused")
        if last.get("swap_bytes") or last.get("ram_bytes", 0) > 0.8 * leg["machine"]["ram_bytes"]:
            leg["swap_gb_added"] = add_swap(self.dir, last.get("machine_swap_bytes", 0))
        # processes the thawed job starts from now on get numbers above every number it already holds
        sh(["sudo", "sh", "-c", f"echo {HIGH_PID + 20000 * (1 + len(self.st['legs']))} > /proc/sys/kernel/ns_last_pid"])
        t = time.time()
        r = sh(["sudo", self.criu, "restore", "-D", self.img, "-o", "restore.log", "-v2", "--manage-cgroups=ignore", "--cpu-cap=cpu" if same else "--cpu-cap=none", "--restore-detached", "--file-locks"])
        leg["thaw_seconds"] = round(time.time() - t, 1)
        if r.returncode != 0:
            # The frozen job is untouched; another machine may be able to thaw it. After three refusals it is lost.
            leg["thaw_error"] = (r.stderr[-300:] + "\n" + tail(os.path.join(self.img, "restore.log"))).strip()
            leg["outcome"] = "not thawed"
            # only refusals on the kind of machine it was frozen on count against it
            refusals = (1 if same else 0) + sum(1 for x in self.st["legs"] if x.get("outcome") == "not thawed" and x.get("same_processor"))
            return self.finish_leg(leg, "paused" if refusals < 3 else "lost")
        self.watch(pid, lambda: os.path.exists(f"/proc/{pid}"), leg)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("action", choices=["start", "resume", "fits"])
    ap.add_argument("--state")
    ap.add_argument("--state-file")
    ap.add_argument("--cross", choices=["never", "try"], default="never")
    ap.add_argument("--leg-seconds", type=float, default=0)
    ap.add_argument("--grace-seconds", type=float, default=600)
    ap.add_argument("--criu", default="criu")
    ap.add_argument("--cwd")
    ap.add_argument("command", nargs="*")
    args = ap.parse_args()
    if args.action == "fits":
        was, now = frozen_on(json.load(open(args.state_file))).get("machine", {}).get("cpu"), machine()["cpu"]
        print(json.dumps({"frozen_on": was, "this_machine": now, "cross": args.cross}))
        sys.exit(0 if was == now or args.cross == "try" else 1)
    job = Job(args)
    if args.action == "start":
        if not args.command:
            sys.exit("relay: start needs a command after --")
        job.start(args.command, args.cwd)
    else:
        job.resume()


if __name__ == "__main__":
    main()
