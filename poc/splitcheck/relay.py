#!/usr/bin/env python3
"""Freeze a long job at the end of one runner's life and carry on with it on the next runner.

A free runner gives a job six hours. A compile or a kernel check that needs longer never finishes there, however
often it is started again. This wraps any command so that it can: the command and everything it started are
frozen by the operating system's own checkpoint tool (CRIU), written to disk, and thawed later, on another
machine, exactly where they stopped. The programs are not changed and do not know.

    relay.py start  --state DIR --leg-seconds S [--criu BIN] [--cwd D] -- command ...
    relay.py resume --state DIR --leg-seconds S [--criu BIN] [--cross try]
    relay.py fits   --state-file state.json [--cross try]      exit 0 if this machine may try to thaw the job
    relay.py disk-make   --state DIR --image FILE                    a new disk for the job, mounted at DIR
    relay.py disk-pack   --state DIR --image FILE --archive OUT     unmount it and pack it to travel
    relay.py disk-unpack --state DIR --image FILE --archive IN      unpack it and mount it at DIR again
    relay.py selftest-move --criu BIN --work SCRATCH                 a frozen SQLite writer survives the move, and
                                                                     a job busy starting processes can be frozen

Runners do not all have the same processor, and a job frozen on one kind cannot simply be thawed on another:
the saved processor state has another layout, and code that chose its fast paths for the first processor may
use instructions the second does not have. Two answers, used together:

  * the job is started "processor-neutral": the C library is told not to pick code that only some processors
    can run (GLIBC_TUNABLES: no AVX-512, no RTM, ...), so what is frozen fits more machines;
  * a leg on another kind of processor either leaves the frozen job for a later leg (--cross never, the default)
    or tries to carry on anyway, without CRIU's processor check (--cross try). That is a gamble, so it is fenced:
      - only while the job says it may: the file $RELAY_CROSSABLE exists (the job makes and removes it). A stage
        whose answer is trusted, such as the kernel check, never changes processor kind in the middle;
      - if the job is refused, dies or ends in failure in the leg that crossed, the leg writes
        DIR/crossing_failed.json and its state must be thrown away: the frozen job from before still stands,
        and that kind of processor is not tried again for it.

Everything the command reads or writes must live under DIR (or be the same bytes at the same path on every
runner, as the system and an installed Lean toolchain are): DIR is what travels between runners.

DIR travels as one disk, not as a pile of files (disk_make / disk_pack / disk_unpack, and `relay.py disk-...`):
an ext4 image, mounted at DIR through the same device (/dev/loop99) on every machine. Copied file by file, every
file came back as a new file with a new identity (inode number), and programs that remember which file they
opened noticed: SQLite refuses to write to a database "moved since it was opened" (12-05, runs 47415030461 and
47388596968: every frugal compile that crossed a leg died at the first write after the thaw, and the cases passed
only on the slowest fallback). On its own disk each file keeps its identity, device and inode, so a thawed program
finds exactly the files it had. Disk-as-memory never goes on that disk ($MEMGUARD_SWAP_DIR, on the machine's own
disk), and free space is always read on the machine's own disk (host_dir). `relay.py selftest-move` proves it:
a process writing to two SQLite databases is frozen, moved both ways, thawed, and must finish its writes.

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

FREEZE_TRIES = 10  # a refused freeze is tried again this many times in all, 3 s apart (see Job.watch)
HIGH_PID = 400000  # the job's processes get numbers no fresh machine is using, so they can have them back
NEUTRAL = "glibc.cpu.hwcaps=-AVX512F,-AVX512VL,-AVX512BW,-AVX512DQ,-AVX512CD,-AVX512_VBMI,-AVX512_VBMI2,-RTM,-HLE,-AMX_TILE,-AMX_INT8,-AMX_BF16,-APX_F,-GFNI,-VAES,-VPCLMULQDQ,-SHA:glibc.cpu.x86_shstk=off"


def sh(cmd):
    return subprocess.run(cmd, capture_output=True, text=True, errors="replace")


DISK_LOOP = 99  # the job's disk is always /dev/loop99, so its files have the same device number on every machine


def host_dir(state):
    """The machine's own disk under the job: where disk-as-memory goes and whose free space counts. With DIR on a disk
    image of its own (disk_make) its free space says nothing about the machine: memguard.swap_dir finds the real
    disk from the mount ($MEMGUARD_SWAP_DIR if set)."""
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import memguard
    return memguard.swap_dir(state)


def disk_attach(state, image):
    """Mount the disk image at `state` through /dev/loop99 (another free loop device if that one cannot be had,
    said so: file identities then keep their inode but not their device number)."""
    node = f"/dev/loop{DISK_LOOP}"
    if not os.path.exists(node):
        sh(["sudo", "mknod", "-m", "660", node, "b", "7", str(DISK_LOOP)])
    # RELAY_LOOP_DIO=1: the loop device reads and writes the image file directly, past the machine's file cache.
    # Without it every block the job writes is cached twice (in the job's disk and again in the image file under
    # it), both copies count against the job's memory group (fence), and the cache of the lower one is written
    # back by the loop device on the job's behalf: a job writing many small files (`modules 1e5`, 12-05) stalled
    # 15 min into every leg there and made almost no progress for 8 hours (DRIP 12-05 18:4x)
    dio = ["--direct-io=on", "--sector-size", "4096"] if os.environ.get("RELAY_LOOP_DIO") == "1" else []
    r = sh(["sudo", "losetup"] + dio + [node, image])
    dev, fixed = node, r.returncode == 0
    if not fixed:
        r2 = sh(["sudo", "losetup", "--find", "--show"] + dio + [image])
        if r2.returncode != 0:
            raise SystemExit(f"relay: no loop device for {image}: {r.stderr.strip()} / {r2.stderr.strip()}")
        dev = r2.stdout.strip()
    sh(["sudo", "mkdir", "-p", state])
    r = sh(["sudo", "mount", "-o", "discard,noinit_itable", dev, state])
    if r.returncode != 0:
        sh(["sudo", "losetup", "-d", dev])
        raise SystemExit(f"relay: cannot mount {image} at {state}: {r.stderr.strip()}")
    got = {"device": dev, "fixed_device": fixed}
    if dio:  # say whether the kernel really took direct I/O (it refuses it quietly on some file systems)
        got["direct_io"] = sh(["cat", f"/sys/block/{os.path.basename(dev)}/loop/dio"]).stdout.strip() == "1"
    return got


def disk_make(state, image, size_bytes=None):
    """A new, empty disk for the job, mounted at `state` and owned by the caller. Its size is the whole disk it sits
    on (the image is sparse: only what is written takes room, and `discard` hands deleted space straight back), so
    the real limit is the machine's free disk, which the memory guard and the freeze check watch (host_dir)."""
    os.makedirs(os.path.dirname(os.path.abspath(image)), exist_ok=True)
    if size_bytes is None:
        st = os.statvfs(os.path.dirname(os.path.abspath(image)))
        size_bytes = st.f_blocks * st.f_frsize
    sh(["sudo", "rm", "-f", image])
    for c in (["truncate", "-s", str(size_bytes), image],
              # no journal: a disk that is always unmounted cleanly before it travels needs none, and a journal
              # would add its size to every frozen state
              ["mkfs.ext4", "-q", "-F", "-m", "0", "-O", "^has_journal", "-E", "lazy_itable_init=1,lazy_journal_init=1", image]):
        r = sh(c)
        if r.returncode != 0:
            raise SystemExit(f"relay: {' '.join(c[:2])}: {(r.stderr or r.stdout).strip()}")
    got = disk_attach(state, image)
    sh(["sudo", "chown", f"{os.getuid()}:{os.getgid()}", state])
    return {**got, "size_bytes": size_bytes}


def holders(state):
    """Processes with anything (working folder, root, open file, mapped file) on the disk mounted at `state`: found by
    that disk's device number, so nothing on any other disk can match. Never this process or the ones above it."""
    dev = os.stat(state).st_dev
    mine, p = set(), os.getpid()
    while p > 1:  # this process and its parents
        mine.add(p)
        try:
            p = int(open(f"/proc/{p}/stat").read().rsplit(")", 1)[1].split()[1])
        except (OSError, ValueError, IndexError):
            break
    found = {}
    for name in os.listdir("/proc"):
        if not name.isdigit() or int(name) in mine or name == "1":
            continue
        paths = []
        for link in ("cwd", "root"):
            try:
                paths.append(os.readlink(f"/proc/{name}/{link}"))
            except OSError:
                pass
        try:
            paths += [os.readlink(f"/proc/{name}/fd/{fd}") for fd in os.listdir(f"/proc/{name}/fd")]
        except OSError:
            pass
        try:
            paths += [line.split(None, 5)[5].strip() for line in open(f"/proc/{name}/maps") if len(line.split(None, 5)) == 6]
        except OSError:
            pass
        for path in paths:
            try:
                if path.startswith("/") and os.stat(path).st_dev == dev:
                    found[int(name)] = (open(f"/proc/{name}/comm").read().strip(), path)
                    break
            except OSError:
                continue
    return found


def disk_detach(state):
    """Unmount the job's disk and free its loop device. After a freeze nothing of the job may run; a process still
    holding a file on that disk (and only on that disk) is stopped first, and named. Never anything wider: 12-05 (run
    47497772745) a leg's runner was shut down while its disk was being unmounted; the fallback then was
    `fuser -km <folder>`, which, if the folder is not (or no longer) a mount, means every process on the machine's
    own disk. If the disk cannot be unmounted it is not packed: the leg fails and the frozen state before it stands."""
    if not os.path.ismount(state):
        raise SystemExit(f"relay: {state} is not a mounted disk; nothing is unmounted or stopped")
    dev = sh(["findmnt", "-n", "-o", "SOURCE", "--target", state]).stdout.strip()
    sh(["sync"])
    sh(["sudo", "fstrim", state])  # deleted space goes back to the machine (discard does it too, as files go)
    tried = []
    for _ in range(10):
        r = sh(["sudo", "umount", state])
        if not os.path.ismount(state):
            break  # unmounted (whatever umount said)
        # read with root's rights: processes run as root (sudo ...) are not visible to this user otherwise
        q = sh(["sudo", sys.executable, os.path.abspath(__file__), "holders", "--state", state])
        try:
            held = {int(k): v for k, v in json.loads(q.stdout or "{}").items()}
        except ValueError:
            held = {}
        tried.append({"umount": (r.stderr or r.stdout).strip()[:200], "held_by": {str(k): v for k, v in held.items()}})
        print(f"relay: {state} busy: {tried[-1]}", file=sys.stderr, flush=True)
        for pid in held:
            sh(["sudo", "kill", "-9", str(pid)])
        time.sleep(2)
    else:
        raise SystemExit(f"relay: {state} could not be unmounted: {json.dumps(tried)[:1500]}")
    if dev.startswith("/dev/loop"):
        sh(["sudo", "losetup", "-d", dev])
    return tried


def disk_pack(state, image, out):
    """Unmount the job's disk and write it to `out` (zstd tar; holes stay holes, so only what is written is read)."""
    busy = disk_detach(state)
    d, name = os.path.split(os.path.abspath(image))
    r = sh(["sudo", "tar", "-C", d, "--sparse", "-I", "zstd -T0 -3", "-cpf", out, name])
    if r.returncode != 0:
        raise SystemExit(f"relay: packing {image}: {r.stderr.strip()}")
    used = sh(["du", "-B1", image]).stdout.split()
    return {"disk_bytes_used": int(used[0]) if used else None, "packed_bytes": os.path.getsize(out), "busy_before_unmount": busy}


def disk_unpack(archive, state, image):
    """The job's disk back from `archive`, mounted at `state` as it was."""
    d = os.path.dirname(os.path.abspath(image))
    os.makedirs(d, exist_ok=True)
    sh(["sudo", "rm", "-f", image])
    r = sh(["sudo", "tar", "-C", d, "-I", "zstd", "-xpf", archive])
    if r.returncode != 0 or not os.path.exists(image):
        raise SystemExit(f"relay: unpacking {archive}: {r.stderr.strip()}")
    return disk_attach(state, image)


def machine():
    cpu = next((line.split(":", 1)[1].strip() for line in open("/proc/cpuinfo") if line.startswith("model name")), "?")
    mem = {line.split(":")[0]: int(line.split()[1]) * 1024 for line in open("/proc/meminfo") if line.split(":")[0] in ("MemTotal", "SwapTotal")}
    flags = next((line.split(":", 1)[1].split() for line in open("/proc/cpuinfo") if line.startswith("flags")), [])
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import memguard
    ram_swap = memguard.ram_swap_kb()[0] * 1024  # compressed memory lives in RAM: no room beyond it
    return {"cpu": cpu, "flags": sorted(flags), "kernel": os.uname().release, "image": os.environ.get("ImageVersion"), "ram_bytes": mem["MemTotal"],
            "swap_bytes": max(0, mem["SwapTotal"] - ram_swap), "ram_swap_bytes": ram_swap,
            "disk_free_bytes": os.statvfs(os.path.expanduser("~")).f_bavail * os.statvfs(os.path.expanduser("~")).f_frsize,
            "mnt_free_bytes": os.statvfs("/mnt").f_bavail * os.statvfs("/mnt").f_frsize if os.path.isdir("/mnt") else 0}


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


def cpu_of(pids):
    """CPU seconds used by these processes and the children they have collected. A thawed process starts again
    from zero, so the difference between the start and the end of one leg is the work the job did in that leg."""
    hz, total = os.sysconf("SC_CLK_TCK") if hasattr(os, "sysconf") else 100, 0
    for pid in pids:
        try:
            f = open(f"/proc/{pid}/stat").read().rsplit(")", 1)[1].split()
            total += sum(int(x) for x in f[11:15])  # utime, stime, cutime, cstime
        except (OSError, ValueError, IndexError):
            pass
    return total / hz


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


def host_files(pids, own):
    """Files outside the relay folder that the job has mapped into memory (shared libraries, the interpreter, the
    toolchain). The thaw refuses if any of them changed size, which happens when the runner image is updated
    between legs (seen: libexpat 186,704 -> 190,808 bytes, 14 hours of work lost). So they travel with the state."""
    found = set()
    for p in pids:
        try:
            for line in open(f"/proc/{p}/maps"):
                parts = line.split(None, 5)
                if len(parts) == 6:
                    path = parts[5].strip()
                    if path.startswith("/") and not path.endswith("(deleted)") and not path.startswith(("/dev/", "/proc/", "/sys/", "/memfd:", own)):
                        found.add(path)
        except OSError:
            pass
    return sorted(f for f in found if os.path.isfile(f))


def carry_host_files(pids, own, dest):
    """Copy the job's mapped host files into the state (contents, mode and times kept)."""
    files = host_files(pids, own)
    sh(["sudo", "mkdir", "-p", dest])
    copied = [f for f in files if sh(["sudo", "cp", "--parents", "-p", f, dest]).returncode == 0]
    # count what actually landed, not what was meant to
    landed = [f for f in copied if os.path.isfile(os.path.join(dest, f.lstrip("/")))]
    return {"files": len(landed), "bytes": sum(os.path.getsize(f) for f in landed), "missed": sorted(set(files) - set(landed))[:20]}


def put_back_host_files(src):
    """Before a thaw: wherever this machine's copy of a carried file differs, mount the carried copy over it (this
    runner is a throwaway machine; programs already running keep the file they opened). Returns what was replaced."""
    replaced = []
    for d, _, fs in os.walk(src):
        for name in fs:
            saved = os.path.join(d, name)
            host = "/" + os.path.relpath(saved, src)
            same = os.path.isfile(host) and os.path.getsize(host) == os.path.getsize(saved) and sh(["cmp", "-s", saved, host]).returncode == 0
            if not same:
                if not os.path.exists(host):
                    sh(["sudo", "mkdir", "-p", os.path.dirname(host)])
                    sh(["sudo", "touch", host])
                if sh(["sudo", "mount", "--bind", saved, host]).returncode == 0:
                    replaced.append(host)
    return replaced


def dir_bytes(path):
    r = sh(["sudo", "du", "-sb", path])
    return int(r.stdout.split()[0]) if r.returncode == 0 else None


def tail(path, n=1500):
    r = sh(["sudo", "tail", "-c", str(n), path])
    return r.stdout


def clear_leftovers(pid):
    """After a thaw that failed, or before the frozen job is packed: no process of the job and no checkpoint tool may
    be left running. 12-04 (run 47302744120): a refused thaw left a `criu restore` holding 12.5 GB; the pack step
    then turned disk-as-memory off with 18 GB on it and 2.6 GB free, and the machine went down. The frozen image
    on disk is what carries the job; anything still running of it is a leftover. Returns what was stopped."""
    stopped = []
    for name in os.listdir("/proc"):
        if not name.isdigit():
            continue
        try:
            comm = open(f"/proc/{name}/comm").read().strip()
        except OSError:
            continue
        if comm == "criu":
            stopped.append(int(name))
    if pid and os.path.exists(f"/proc/{pid}"):
        stopped.extend(tree(pid))
    for p in sorted(set(stopped)):
        sh(["sudo", "kill", "-9", str(p)])
    deadline = time.time() + 60
    while time.time() < deadline and any(os.path.exists(f"/proc/{p}") for p in stopped):
        time.sleep(1)
    return sorted(set(stopped))


def add_swap(state, want_bytes):
    """A frozen job that was using disk as memory needs that much again before it can be thawed."""
    have = machine()["swap_bytes"]
    if want_bytes <= have:
        return 0
    where = host_dir(state)
    free = os.statvfs(where).f_bavail * os.statvfs(where).f_frsize
    gb = int(min(want_bytes - have, free - (12 << 30)) / (1 << 30))
    path = os.path.join(where, "relay-swapfile")
    if gb < 1:
        return 0
    cmds = [["sudo", "fallocate", "-l", f"{gb}G", path], ["sudo", "chmod", "600", path], ["sudo", "mkswap", path], ["sudo", "swapon", path]]
    return gb if all(sh(c).returncode == 0 for c in cmds) else 0


def frozen_on(st):
    """The leg that froze the job as it now lies on disk."""
    return next((x for x in reversed(st["legs"]) if x.get("outcome") == "paused"), {})


def same_kind(frozen, here):
    """Is `here` the kind of machine the job was frozen on? The same processor name is not enough: two runners
    named "AMD EPYC 9V74" differed in what the hypervisor lets through (one had the AVX-512 state, one did not;
    CRIU: "CPU xfeatures has unsupported bits (0xe0)"). So the name must match AND this machine must have every
    processor feature the freezing machine had (when both lists are known)."""
    if frozen.get("cpu") != here.get("cpu"):
        return False
    had, has = set(frozen.get("flags") or []), set(here.get("flags") or [])
    return not had or not has or had <= has


def may_thaw(st, here, cross, avoid=()):
    """May this machine (machine()) try to carry the frozen job on? Returns (yes or no, why, same kind)."""
    last = frozen_on(st)
    cpu = here["cpu"]
    if same_kind(last.get("machine", {}), here):
        return True, "same kind of processor", True
    if cross != "try":
        return False, "another kind of processor", False
    if not last.get("crossable"):
        return False, "frozen in a stage that stays on one kind of processor", False
    if any(a.get("cpu") == cpu and a.get("state_legs") == len(st["legs"]) for a in avoid):
        return False, "this kind of processor already failed to carry this frozen job on", False
    return True, "another kind of processor: trying", False


def read_avoid(path):
    out = []
    for root, _, files in os.walk(path or ""):
        out += [json.load(open(os.path.join(root, f))) for f in files if f.endswith(".json")]
    return out


class Job:
    def __init__(self, args):
        self.dir = os.path.abspath(args.state)
        self.criu = args.criu
        self.leg_seconds = args.leg_seconds
        self.grace = args.grace_seconds
        self.cross = args.cross
        self.avoid = read_avoid(args.avoid_dir)
        self.crossable_file = os.path.join(self.dir, "crossable")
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
        print(json.dumps({"status": status, "leg": len(self.st["legs"]), **{k: leg.get(k) for k in ("action", "outcome", "same_processor", "crossable", "ran_seconds", "busy_cores", "image_bytes", "freeze_seconds", "thaw_seconds")}}))

    def watch(self, pid, alive, leg):
        """Let the job run for this leg's time. Then freeze it, unless it has ended."""
        start = time.time()
        cpu0 = cpu_of(tree(pid))

        def ended():
            return os.path.exists(self.exit_file) or not alive()

        while time.time() - start < self.leg_seconds and not ended():
            time.sleep(0.5)
        if not ended():
            pids = tree(pid)
            leg["processes"] = len(pids)
            # how busy the job was this leg, in processor cores on average: a job that waits on a stuck disk or
            # lock for a whole leg shows as about 0 (12-05: `modules 1e5` made no progress for 8 hours and every
            # leg still counted as a normal pause). The workflow stops a job whose legs show no work (STALL_BUSY).
            leg["cpu_seconds"] = round(max(0.0, cpu_of(pids) - cpu0), 1)
            leg["busy_cores"] = round(leg["cpu_seconds"] / max(1.0, time.time() - start), 3)
            leg["ram_bytes"], leg["swap_bytes"] = memory_of(pids)
            leg["machine_swap_bytes"] = machine()["swap_bytes"]
            leg["crossable"] = os.path.exists(self.crossable_file)
            sh(["sudo", "rm", "-rf", self.img])
            # a frozen image is at most what the job holds in RAM and on disk-as-memory; it is written while the
            # disk-as-memory still exists. The memory guard keeps room for it (memguard.swap_room_gb); if there is
            # none all the same, do not try: a full disk can take the runner down with it. The job is then given
            # up here, said so, and not packed.
            st = os.statvfs(host_dir(self.dir))
            leg["disk_free_bytes"] = st.f_bavail * st.f_frsize
            need = leg["ram_bytes"] + leg["swap_bytes"] + (2 << 30)
            if leg["disk_free_bytes"] < need:
                leg["freeze_error"] = f"no room on disk to freeze: needs about {need >> 30} GB, {leg['disk_free_bytes'] >> 30} GB free"
                for p in reversed(pids):
                    sh(["sudo", "kill", "-9", str(p)])
                leg["ran_seconds"] = round(time.time() - start, 1)
                leg["outcome"] = "lost"
                return self.finish_leg(leg, "lost")
            os.makedirs(self.img)
            leg["unfenced"] = self.unfence()
            # A refusal is often a passing state of a busy job, not of the job as such: 12-05 (run 47499831428) a
            # freeze was refused because one of the job's processes had just ended and was not yet collected
            # ("Zombies with threads are not supported"), a moment of milliseconds in a job that starts thousands
            # of short processes. A failed dump leaves the job running as it was, so it is simply tried again, a
            # few seconds apart, before the job is given its last stretch (and, at worst, lost with hours of work).
            leg["freeze_attempts"] = []
            for attempt in range(FREEZE_TRIES):
                if attempt:
                    time.sleep(3)
                    if ended():
                        break
                    for x in os.listdir(self.img):  # what the failed try wrote; the carried host files stay
                        if x != "hostfiles":
                            sh(["sudo", "rm", "-rf", os.path.join(self.img, x)])
                # the job's mapped host files, taken again on every try: processes come and go
                leg["host_files"] = carry_host_files(tree(pid), self.dir, os.path.join(self.img, "hostfiles"))
                t = time.time()
                r = sh(["sudo", self.criu, "dump", "-t", str(pid), "-D", self.img, "-o", "dump.log", "-v2", "--manage-cgroups=ignore", "--cpu-cap=cpu", "--ghost-limit", str(1 << 30), "--file-locks", "--timeout", "3600"])
                leg["freeze_seconds"] = round(time.time() - t, 1)
                if r.returncode == 0:
                    leg["ran_seconds"] = round(t - start, 1)
                    leg["image_bytes"] = dir_bytes(self.img)
                    leg["outcome"] = "paused"
                    return self.finish_leg(leg, "paused")
                err = (r.stderr[-300:] + "\n" + tail(os.path.join(self.img, "dump.log"))).strip()
                leg["freeze_attempts"].append(err.splitlines()[-2][:200] if len(err.splitlines()) > 1 else err[:200])
                if not alive():
                    break
            # It could not be frozen. It is still running: say why, and give it a last stretch to end by itself.
            leg["freeze_error"] = err
            if alive():
                self.fence(pid)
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

    def unfence(self):
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        import memguard
        return memguard.unfence()

    def fence(self, pid):
        """Hold the job under a line below RAM (memguard.fence), so the machine and its agent keep a reserve; done
        again after every thaw, which brings the job back outside any group. Twice, a moment apart, to catch
        processes started while the first was being moved."""
        if os.environ.get("RELAY_FENCE") == "0":  # A/B switch (12-05): the job without a memory group line
            return None
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        import memguard
        where = memguard.fence(tree(pid))
        time.sleep(1)
        return memguard.fence(tree(pid)) or where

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
        env = dict(os.environ, RELAY_EXIT=self.exit_file, RELAY_CROSSABLE=self.crossable_file, UV_USE_IO_URING="0", GLIBC_TUNABLES=NEUTRAL)
        out = open(os.path.join(self.dir, "out.log"), "ab")
        p = subprocess.Popen(["sh", "-c", wrapper, "relay"] + cmd, cwd=cwd, env=env, stdin=subprocess.DEVNULL, stdout=out, stderr=out, start_new_session=True)
        self.st["pid"] = p.pid
        self.save()
        leg["fence"] = self.fence(p.pid)
        self.watch(p.pid, lambda: p.poll() is None, leg)

    def resume(self):
        if self.st["status"] != "paused":
            sys.exit(f"relay: nothing to continue in {self.dir} ({self.st['status']})")
        pid = self.st["pid"]
        legs_before = len(self.st["legs"])
        leg = {"action": "resume", "machine": machine()}
        last = frozen_on(self.st)
        ok, why, same = may_thaw(self.st, leg["machine"], self.cross, self.avoid)
        leg["frozen_on"], leg["same_processor"], leg["why"] = last.get("machine", {}).get("cpu"), same, why
        leg["flags_missing_here"] = sorted(set(last.get("machine", {}).get("flags", [])) - set(leg["machine"]["flags"]))
        if not ok:
            leg["outcome"] = "left for another machine"
            return self.finish_leg(leg, "paused")
        # what the job itself held (in RAM and on disk-as-memory) must fit here before it can be thawed: this
        # machine's RAM, plus disk-as-memory for the rest and 4 GB to spare. Only that much: the memory guard
        # inside the job (memguard.py) adds more later if the job needs it, while the disk can spare it. (Until
        # 12-03 the frozen machine's whole disk-as-memory was made again, which could take the disk the guard
        # needs, and a 96 GB compressed-memory device turned into 96 GB of disk.)
        need = last.get("ram_bytes", 0) + last.get("swap_bytes", 0) + (4 << 30) - leg["machine"]["ram_bytes"]
        if need > leg["machine"]["swap_bytes"]:
            leg["swap_gb_added"] = add_swap(self.dir, need)
        # Never thaw into less than the job held: the restore would take the machine down with it (12-04 19:11,
        # a 35.6 GB job thawed into 16 GB of RAM and 18 GB of disk-as-memory: the runner was lost, not the job's
        # state). Refused instead, with the numbers; a job too big for two machines in a row is lost for good,
        # with that reason, rather than taking runners down one after another.
        here_now = machine()
        held = last.get("ram_bytes", 0) + last.get("swap_bytes", 0)
        room = here_now["ram_bytes"] + here_now["swap_bytes"]
        if held + (1 << 30) > room:
            leg["thaw_error"] = (f"does not fit: the frozen job held {held / 2**30:.1f} GB, this machine can hold "
                                 f"{room / 2**30:.1f} GB (RAM and disk-as-memory, with {here_now['disk_free_bytes'] / 2**30:.1f} GB of disk left)")
            leg["outcome"] = "not thawed"
            leg["too_big"] = True
            too_big = 1 + sum(1 for x in self.st["legs"] if x.get("too_big"))
            return self.finish_leg(leg, "paused" if too_big < 2 else "lost")
        # processes the thawed job starts from now on get numbers above every number it already holds
        sh(["sudo", "sh", "-c", f"echo {HIGH_PID + 20000 * (1 + legs_before)} > /proc/sys/kernel/ns_last_pid"])
        tamper = os.environ.get("RELAY_TEST_TAMPER")
        if tamper and os.path.isdir(os.path.join(self.img, "hostfiles")):
            # test only: imitate a runner image update by giving one carried file a new size on this machine
            # (a new file renamed into place, so programs already running keep theirs)
            for d, _, fs in os.walk(os.path.join(self.img, "hostfiles")):
                for name in fs:
                    if name.startswith(tamper):
                        host = "/" + os.path.relpath(os.path.join(d, name), os.path.join(self.img, "hostfiles"))
                        sh(["sudo", "sh", "-c", f'cp -p "{host}" "{host}.new" && printf x >> "{host}.new" && mv "{host}.new" "{host}"'])
                        leg.setdefault("tampered", []).append(host)
        if os.path.isdir(os.path.join(self.img, "hostfiles")):
            leg["host_files_replaced"] = put_back_host_files(os.path.join(self.img, "hostfiles"))
        t = time.time()
        r = sh(["sudo", self.criu, "restore", "-D", self.img, "-o", "restore.log", "-v2", "--manage-cgroups=ignore", "--cpu-cap=cpu" if same else "--cpu-cap=none", "--restore-detached", "--file-locks"])
        leg["thaw_seconds"] = round(time.time() - t, 1)
        if r.returncode != 0:
            # The frozen job is untouched; another machine may be able to thaw it. Only refusals on the kind of
            # machine it was frozen on count against it: after three of those it is lost.
            leg["thaw_error"] = (r.stderr[-300:] + "\n" + tail(os.path.join(self.img, "restore.log"))).strip()
            leg["outcome"] = "not thawed"
            leg["leftovers_stopped"] = len(clear_leftovers(pid))
            refusals = (1 if same else 0) + sum(1 for x in self.st["legs"] if x.get("outcome") == "not thawed" and x.get("same_processor"))
            self.finish_leg(leg, "paused" if refusals < 6 else "lost")
        else:
            # thawed: the image has done its work, and its disk is wanted for disk-as-memory and the next freeze
            sh(["sudo", "rm", "-rf", self.img])
            leg["fence"] = self.fence(pid)
            self.watch(pid, lambda: os.path.exists(f"/proc/{pid}"), leg)
        failed = leg["outcome"] in ("not thawed", "lost") or (leg["outcome"] == "done" and self.st.get("exit") != 0)
        if not same and failed:
            # The gamble did not pay. Whoever runs the legs must throw this leg's state away.
            note = {"cpu": leg["machine"]["cpu"], "state_legs": legs_before, "frozen_on": leg["frozen_on"], "outcome": leg["outcome"], "exit": self.st.get("exit"),
                    "ran_seconds": leg.get("ran_seconds"), "flags_missing_here": leg["flags_missing_here"], "error": leg.get("thaw_error") or leg.get("freeze_error")}
            json.dump(note, open(os.path.join(self.dir, "crossing_failed.json"), "w"), indent=1)
            print(json.dumps({"crossing_failed": {k: note[k] for k in ("cpu", "frozen_on", "outcome", "exit", "ran_seconds")}}))


WRITER = r"""
import os, sqlite3, sys, time
d, n = sys.argv[1], int(sys.argv[2])
# one database in each of SQLite's two ways of writing (rollback journal, write-ahead log), open from start to end
a = sqlite3.connect(os.path.join(d, "journal.db")); a.execute("create table if not exists t (i)")
b = sqlite3.connect(os.path.join(d, "wal.db")); b.execute("pragma journal_mode=wal"); b.execute("create table if not exists t (i)")
for i in range(n):
    for c in (a, b):
        c.execute("insert into t values (?)", (i,)); c.commit()
    time.sleep(0.1)
# and a new connection to the same file after the move, beside the old one
c = sqlite3.connect(os.path.join(d, "journal.db")); c.execute("insert into t values (-1)"); c.commit()
got = [x.execute("select count(*) from t").fetchone()[0] for x in (a, b)]
print("writer:", got)
sys.exit(0 if got == [n + 1, n] else 3)
"""


CHURN = r"""
import os, subprocess, sys, time
# keeps starting short processes that each run a second thread and end at once, and collects them only now and
# then, so at any moment some have ended and are not yet collected (the state a freeze was refused in, 12-05)
d, n = sys.argv[1], int(sys.argv[2])
kid = "import threading, time, os; threading.Thread(target=time.sleep, args=(5,), daemon=True).start(); time.sleep(0.01); os._exit(0)"
done, live = 0, []
while done < n:
    live.append(subprocess.Popen([sys.executable, "-c", kid]))
    time.sleep(0.02)
    if len(live) >= 20:
        time.sleep(0.3)
        for p in live:
            p.wait()
        done += len(live)
        live = []
print("churn:", done)
"""


def selftest_move(criu, work, n=150, freeze_after=6):
    """A process writing to SQLite databases is frozen, its folder is moved off and back the way the legs move it,
    and it is thawed. Two ways of moving: file by file (the old way: expected to be refused, which shows the test
    sees the problem) and as one disk (the way the legs move it now: must finish every write). Same machine, so
    only the move differs. Exit 0 if the disk way works."""
    me, py = os.path.abspath(__file__), sys.executable
    out = {}
    for route in ("files", "disk", "churn"):
        base = os.path.join(os.path.abspath(work), route)
        job, image, arch = os.path.join(base, "job"), os.path.join(base, "job.img"), os.path.join(base, "moved.tar.zst")
        if os.path.ismount(job):
            disk_detach(job)
        sh(["sudo", "rm", "-rf", base])
        os.makedirs(base)
        if route in ("disk", "churn"):
            disk_make(job, image, 2 << 30)
        else:
            os.makedirs(job)
        script, count = (CHURN, "800") if route == "churn" else (WRITER, str(n))
        open(os.path.join(job, "writer.py"), "w").write(script)
        start = sh([py, me, "start", "--state", job, "--criu", criu, "--leg-seconds", str(freeze_after), "--cwd", job, "--",
                    py, os.path.join(job, "writer.py"), job, count])
        st = json.load(open(os.path.join(job, "state.json")))
        rec = {"frozen": st["status"] == "paused"}
        if st["status"] != "paused":
            last = st["legs"][-1] if st.get("legs") else {}
            rec["why"] = {"outcome": last.get("outcome"), "freeze_error": (last.get("freeze_error") or "")[-1500:],
                          "disk_free_bytes": last.get("disk_free_bytes"), "relay": (start.stdout + start.stderr)[-400:],
                          "log": tail(os.path.join(job, "out.log"), 400)}
            out[route] = rec
            continue
        sh([py, me, "clear", "--state", job])
        rec["freeze_attempts"] = st["legs"][-1].get("freeze_attempts")
        if route in ("disk", "churn"):
            rec["pack"] = disk_pack(job, image, arch)
            sh(["sudo", "rm", "-f", image])
            disk_unpack(arch, job, image)
        else:
            sh(["sudo", "tar", "-C", base, "-I", "zstd", "-cpf", arch, "job"])
            sh(["sudo", "rm", "-rf", job])
            sh(["sudo", "tar", "-C", base, "-I", "zstd", "-xpf", arch])
        resume = sh([py, me, "resume", "--state", job, "--criu", criu, "--leg-seconds", "120", "--grace-seconds", "5"])
        st = json.load(open(os.path.join(job, "state.json")))
        rec.update({"status": st["status"], "exit": st.get("exit"), "log": tail(os.path.join(job, "out.log"), 300).strip()[-300:]})
        if st["status"] != "done":
            last = st["legs"][-1]
            rec["why"] = {"outcome": last.get("outcome"), "thaw_error": (last.get("thaw_error") or "")[-1500:],
                          "freeze_error": (last.get("freeze_error") or "")[-800:], "relay": (resume.stdout + resume.stderr)[-400:]}
        out[route] = rec
        if route in ("disk", "churn"):
            disk_detach(job)
    out["moved_as_one_disk_works"] = out["disk"].get("status") == "done" and out["disk"].get("exit") == 0
    out["busy_job_freezes"] = out["churn"].get("status") == "done" and out["churn"].get("exit") == 0
    out["moved_file_by_file_refused"] = not (out["files"].get("status") == "done" and out["files"].get("exit") == 0)
    print(json.dumps(out, indent=1))
    if not out["moved_file_by_file_refused"]:
        print("::warning::relay selftest-move: the file-by-file move did not break the writer here, so this machine does not show what the disk move guards against")
    return 0 if out["moved_as_one_disk_works"] and out["busy_job_freezes"] else 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("action", choices=["start", "resume", "fits", "clear", "disk-make", "disk-pack", "disk-unpack", "selftest-move", "holders"])
    ap.add_argument("--image", help="disk-*: the job's disk image file")
    ap.add_argument("--archive", help="disk-pack / disk-unpack: the packed disk")
    ap.add_argument("--work", help="selftest-move: a scratch folder")
    ap.add_argument("--state")
    ap.add_argument("--state-file")
    ap.add_argument("--cross", choices=["never", "try"], default="never")
    ap.add_argument("--avoid-dir")
    ap.add_argument("--leg-seconds", type=float, default=0)
    ap.add_argument("--grace-seconds", type=float, default=600)
    ap.add_argument("--criu", default="criu")
    ap.add_argument("--cwd")
    ap.add_argument("command", nargs="*")
    args = ap.parse_args()
    if args.action == "fits":
        st, here = json.load(open(args.state_file)), machine()
        now = here["cpu"]
        ok, why, _ = may_thaw(st, here, args.cross, read_avoid(args.avoid_dir))
        print(json.dumps({"frozen_on": frozen_on(st).get("machine", {}).get("cpu"), "crossable": frozen_on(st).get("crossable"), "this_machine": now, "may_try": ok, "why": why}))
        sys.exit(0 if ok else 1)
    if args.action == "disk-make":
        print(json.dumps(disk_make(args.state, args.image)))
        sys.exit(0)
    if args.action == "disk-pack":
        print(json.dumps(disk_pack(args.state, args.image, args.archive)))
        sys.exit(0)
    if args.action == "disk-unpack":
        print(json.dumps(disk_unpack(args.archive, args.state, args.image)))
        sys.exit(0)
    if args.action == "holders":
        print(json.dumps({str(k): v for k, v in holders(args.state).items()}) if os.path.ismount(args.state) else "{}")
        sys.exit(0)
    if args.action == "selftest-move":
        sys.exit(selftest_move(args.criu, args.work))
    if args.action == "clear":
        # before packing a frozen job: nothing of it may still run (see clear_leftovers)
        st = json.load(open(os.path.join(args.state, "state.json")))
        if st.get("status") == "paused":
            print(json.dumps({"leftovers_stopped": clear_leftovers(st.get("pid"))}))
        sys.exit(0)
    job = Job(args)
    if args.action == "start":
        if not args.command:
            sys.exit("relay: start needs a command after --")
        job.start(args.command, args.cwd)
    else:
        job.resume()


if __name__ == "__main__":
    main()
