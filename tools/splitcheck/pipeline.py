#!/usr/bin/env python3
"""Drive a split check: plan chunks, emit and check each chunk with a kernel receipt, and join receipts.

    pipeline.py plan   --tables T --work W --target-nodes N
    pipeline.py chunks --tables T --work W --nanoda BIN [--shard i/n] [--threads 4] [--inline-ladder 0,2,4]
    pipeline.py join   --work W --permitted propext,Classical.choice,Quot.sound [--targets a,b] [--all-theorems]

Nothing in this file is trusted: the verdict is the bookkeeper's.
"""

from __future__ import annotations

import argparse
import glob
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time

PIECE_NAME_RE = re.compile(r"^c([0-9]{5})([ab]{0,32})$")
MAX_DECL_BOUND = 100_000_000


def _checked_path(path: str, *, allow_home: bool = False) -> str:
    real = os.path.realpath(path)
    cwd_real = os.path.realpath(os.getcwd())
    candidates = [
        cwd_real,
        os.path.dirname(cwd_real),
        os.path.dirname(os.path.dirname(cwd_real)),
        tempfile.gettempdir(),
        os.environ.get("RUNNER_TEMP", ""),
    ]
    if allow_home:
        candidates.append(os.path.expanduser("~"))
    roots = [os.path.realpath(r) for r in candidates if r]
    if not any(real == r or real.startswith(r + os.sep) for r in roots):
        raise ValueError(f"{path}: path must stay inside the workspace or temporary directory")
    return real


def _clean_piece_name(raw: object) -> str | None:
    """Reconstruct a canonical chunk piece name (`c00000`, `c00000a`, ...) from parsed ints + literals."""
    if not isinstance(raw, str):
        return None
    m = PIECE_NAME_RE.fullmatch(raw)
    if not m:
        return None
    idx = int(m.group(1))
    suffix = "".join("a" if ch == "a" else "b" for ch in m.group(2))
    return f"c{idx:05d}{suffix}"


def _checked_nat(raw: object, upper: int = MAX_DECL_BOUND) -> int:
    if isinstance(raw, bool) or not isinstance(raw, int) or not (0 <= raw <= upper):
        raise ValueError(f"integer out of bounds: {raw!r}")
    return int(raw)


def run(cmd: list[str], mem_cap_gb: float | None = None, stack_gb: float | None = None, watch=None, **kw):
    """Run a command; return (exit code, stdout, seconds, peak RSS in bytes)."""
    start = time.time()
    if mem_cap_gb and sys.platform.startswith("linux"):
        import resource

        cap = int(mem_cap_gb * (1 << 30))
        stack = int(stack_gb * (1 << 30)) if stack_gb else None

        def limits() -> None:
            resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
            if stack:
                hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
                soft = stack if hard == resource.RLIM_INFINITY else min(stack, hard)
                resource.setrlimit(resource.RLIMIT_STACK, (soft, hard))

        kw["preexec_fn"] = limits
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True, **kw)
    assert p.stdout is not None
    if watch:
        watch(p)
    out = p.stdout.read()
    p.stdout.close()
    _, status, ru = os.wait4(p.pid, 0)
    p.returncode = os.waitstatus_to_exitcode(status)
    rss = ru.ru_maxrss if sys.platform == "darwin" else ru.ru_maxrss * 1024
    return p.returncode, out, time.time() - start, rss


def stop_at_refusal(p: subprocess.Popen, err_fd: int, over: threading.Event, stopped: list[int]) -> None:
    """Stop a `bookkeeper receipt` child kernel soon after its first panic refusal."""
    at, tail = 0, b""
    while not over.wait(1):
        b = os.pread(err_fd, 1 << 16, at)
        at += len(b)
        tail = tail[-64:] + b
        if b"panicked at" in tail:
            children = subprocess.run(["pgrep", "-P", str(p.pid)], capture_output=True, text=True, check=False).stdout.split()
            for k in children:
                if over.is_set():
                    return
                try:
                    os.kill(int(k), 9)
                    stopped.append(int(k))
                except OSError:
                    pass
            return


def run_logged(cmd: list[str], mem_cap_gb: float | None = None, stack_gb: float | None = None, env=None, stopped=None):
    """As run(), keeping stderr tail: returns (exit code, stdout, seconds, peak RSS, stderr tail)."""
    with tempfile.TemporaryFile(mode="w+", errors="replace") as err:
        over: threading.Event = threading.Event()
        threads: list[threading.Thread] = []

        def watch(p: subprocess.Popen) -> None:
            th = threading.Thread(target=stop_at_refusal, args=(p, err.fileno(), over, stopped), daemon=True)
            threads.append(th)
            th.start()

        code, out, secs, rss = run(
            cmd,
            mem_cap_gb=mem_cap_gb,
            stack_gb=stack_gb,
            watch=None if stopped is None else watch,
            stderr=err,
            env=env,
        )
        over.set()
        for th in threads:
            th.join()
        err.seek(0, os.SEEK_END)
        err.seek(max(0, err.tell() - 4000))
        tail = err.read()
    sys.stderr.write(tail[-1500:])
    return code, out, secs, rss, tail


def _read_json(path: str):
    checked = _checked_path(path)
    with open(checked, encoding="utf-8") as f:
        return json.load(f)


def _write_json(path: str, obj, indent: int | None = None) -> None:
    checked = _checked_path(path)
    with open(checked, "w", encoding="utf-8") as f:
        json.dump(obj, f, indent=indent)


def accepted(prefix: str, need_kernel: bool = True) -> bool:
    """Return True when `prefix` holds an accepted receipt (or a well-formed receipt when `need_kernel=False`)."""
    try:
        checked_prefix = _checked_path(prefix)
        meta = _read_json(checked_prefix + ".json")
    except (OSError, ValueError):
        return False
    if not isinstance(meta, dict):
        return False
    if not need_kernel:
        return meta.get("format") == "splitcheck-receipt/1" and os.path.exists(checked_prefix + ".bin")
    kernel = meta.get("kernel")
    return bool(isinstance(kernel, dict) and kernel.get("ok"))


def pieces(rdir: str, name: str, need_kernel: bool = True) -> list[str] | None:
    """Return the receipt name(s) standing for planned chunk `name`, or None if incomplete."""
    clean_base = _clean_piece_name(name)
    if clean_base is None:
        return None
    rdir_real = _checked_path(rdir)
    if accepted(os.path.join(rdir_real, clean_base), need_kernel):
        return [clean_base]
    try:
        parts = _read_json(os.path.join(rdir_real, clean_base + ".parts"))
    except (OSError, ValueError):
        return None
    if not isinstance(parts, list) or not parts or len(parts) > 1024:
        return None
    cleaned: list[str] = []
    for raw_item in parts:
        cn = _clean_piece_name(raw_item)
        if cn is None or not accepted(os.path.join(rdir_real, cn), need_kernel):
            return None
        cleaned.append(cn)
    return cleaned


def _copy_receipt_files(header: str, rdir: str) -> None:
    name = os.path.basename(header)[: -len(".json")]
    base = header[: -len(".json")]
    if name.endswith(".kernel") or accepted(os.path.join(rdir, name)) or not accepted(base):
        return
    for ext in (".json", ".bin", ".uses.bin"):
        if ext == ".uses.bin" and not os.path.exists(base + ext):
            continue
        shutil.copy(base + ext, os.path.join(rdir, name + ext))


def gather(sources: list[str], dest: str) -> None:
    """Copy accepted receipts from `sources` into `dest/receipts`."""
    found: list[str] = []
    for root in sources:
        for p in glob.glob(os.path.join(root, "**", "receipts"), recursive=True):
            if os.path.basename(os.path.dirname(p)) == "w":
                found.append(os.path.dirname(p))
    ordered = sorted(set(found), key=lambda p: ("prior" in p, p))
    print(f"gathering receipts from {len(ordered)} folder(s)", file=sys.stderr)
    rdir = os.path.join(dest, "receipts")
    os.makedirs(rdir, exist_ok=True)
    parts_files: list[str] = []
    for src in ordered:
        for extra in glob.glob(os.path.join(src, "plan.json")) + glob.glob(os.path.join(src, "chunks-*.jsonl")):
            if not os.path.exists(os.path.join(dest, os.path.basename(extra))):
                shutil.copy(extra, dest)
        for header in sorted(glob.glob(os.path.join(src, "receipts", "*.json"))):
            _copy_receipt_files(header, rdir)
        parts_files.extend(glob.glob(os.path.join(src, "receipts", "*.parts")))
    for pf in parts_files:
        name = _clean_piece_name(os.path.basename(pf)[: -len(".parts")])
        if name is None:
            continue
        part_list = _read_json(pf)
        if not isinstance(part_list, list) or not part_list or len(part_list) > 1024:
            continue
        clean_parts = [_clean_piece_name(x) for x in part_list]
        if (
            all(cp is not None for cp in clean_parts)
            and not accepted(os.path.join(rdir, name))
            and all(accepted(os.path.join(rdir, cp)) for cp in clean_parts if cp is not None)
        ):
            shutil.copy(pf, rdir)


def _validate_executable(path: str, name: str) -> str:
    real = os.path.realpath(path)
    if not os.path.isfile(real) or not os.access(real, os.X_OK):
        sys.exit(f"pipeline: --{name} is not an executable file: {real}")
    return real


def tool(args: argparse.Namespace, name: str) -> str:
    raw = getattr(args, name, None)
    if not raw:
        sys.exit(f"pipeline: missing required --{name} <executable>")
    return _validate_executable(str(raw), name)


def plan(args: argparse.Namespace) -> None:
    os.makedirs(args.work, exist_ok=True)
    cmd = [tool(args, "splitter"), "plan", args.tables, "--target-nodes", str(args.target_nodes)]
    if args.one_per_module_from is not None:
        cmd += ["--one-per-module-from", str(args.one_per_module_from)]
    code, out, _, _ = run(cmd)
    if code:
        sys.exit("pipeline: plan failed")
    with open(os.path.join(args.work, "plan.json"), "w", encoding="utf-8") as f:
        f.write(out)
    p = json.loads(out)
    print(f"{len(p['chunks'])} chunks for {p['decl_lines']} declaration lines, {p['exprs']} expression nodes")
    for c in sorted(p["chunks"], key=lambda c: -c["own_nodes"])[:5]:
        print(f"  largest: chunk {c['chunk']}: {c['own_nodes']} nodes in {c['hi'] - c['lo']} declaration lines")


def _select_chunks(all_chunks: list[dict], shard: str | None, only: str | None) -> list[dict]:
    todo = list(all_chunks)
    if shard:
        i, n = (int(x) for x in shard.split("/"))
        todo = [c for c in todo if c["chunk"] % n == i]
    if only:
        total = len(all_chunks)
        named = {"first": 0, "q1": total // 4, "mid": total // 2, "q3": 3 * total // 4, "last": total - 1}
        wanted = {named[x] if x in named else int(x) for x in only.split(",")}
        todo = [c for c in todo if c["chunk"] in wanted]
    return todo


def _load_known_hints(need_kernel: bool) -> set[str]:
    known_file = os.path.join(os.path.dirname(os.path.abspath(__file__)), "hints", "known.txt")
    if not need_kernel or os.environ.get("SPLITCHECK_KNOWN_HINTS") == "0" or not os.path.exists(known_file):
        return set()
    with open(known_file, encoding="utf-8") as f:
        return {x.strip() for x in f if x.strip() and not x.startswith("#")}


def _ask_hints(
    hints_bin: str, prefix: str, path: str, threads: int, mem_cap_gb: float | None, hints: set[str], tries: list, soon: bool
) -> set[str]:
    cfg = prefix + ".hints.json"
    _write_json(
        cfg,
        {
            "export_file_path": path,
            "use_stdin": False,
            "num_threads": threads,
            "stack_size_bytes": 1 << 30,
            "unsafe_permit_all_axioms": True,
            "unpermitted_axiom_hard_error": False,
            "nat_extension": True,
            "string_extension": True,
            "print_success_message": True,
        },
    )
    cap = mem_cap_gb + threads if mem_cap_gb else None
    code, out, secs, rss, _ = run_logged([hints_bin, cfg], mem_cap_gb=cap, env=dict(os.environ, NANODA_HINTS="soon" if soon else "1"))
    found = {line.split("\t", 1)[1] for line in out.splitlines() if line.startswith("HINT\t")}
    refused = next((int(line.split("\t")[1]) for line in out.splitlines() if line.startswith("REFUSED\t")), None)
    who = [line.split("\t", 1)[1][:2000] for line in out.splitlines() if line.startswith("WHO\t")][:50]
    tries.append(
        {
            "piece": os.path.basename(prefix),
            "hints_pass": True,
            "soon": soon,
            "named": len(found),
            "new": len(found - hints),
            "refused_declarations": refused,
            "who": who,
            "exit": code,
            "seconds": round(secs, 2),
            "peak_rss_bytes": rss,
        }
    )
    for w in who[:5]:
        print(f"  {os.path.basename(prefix)}: refused: {w[:400]}", flush=True)
    return found


def _classify_receipt_outcome(code: int, receipt: dict, stopped: list[int], err: str) -> str:
    if code == 0:
        return "accepted"
    k = receipt.get("kernel") or {}
    if k.get("exit") == 101 or stopped:
        return "refused"
    if "stack overflow" in err or "overflowed its stack" in err:
        return "stack"
    return "memory"


def _next_resource_step(how: str, threads: int, stack_mb: int) -> tuple[int, int] | None:
    if how == "stack" and stack_mb < 1024:
        return threads, 1024
    if how == "stack" and stack_mb < 8192:
        return 1, 8192
    if how == "memory" and threads > 1:
        return 1, stack_mb
    return None


class _ChunkRunner:
    def __init__(self, args: argparse.Namespace, splitter: str, bookkeeper: str, nanoda: str | None, need_kernel: bool) -> None:
        self.args = args
        self.splitter = splitter
        self.bookkeeper = bookkeeper
        self.nanoda = nanoda
        self.need_kernel = need_kernel
        self.rdir = os.path.join(args.work, "receipts")
        self.cdir = os.path.join(args.work, "chunks")
        self.ladder = [int(x) for x in args.inline_ladder.split(",")]
        self.hints_bin = _validate_executable(str(args.hints_bin), "hints-bin") if args.hints_bin else None
        self.known = _load_known_hints(need_kernel)

    def _emit_chunk(self, lo: int, hi: int, name: str, prefix: str, path: str, depth: int, hints: set[str], tries: list) -> dict | None:
        cmd = [self.splitter, "emit", self.args.tables, "--lo", str(lo), "--hi", str(hi), "--out", path, "--inline-depth", str(depth)]
        if hints:
            with open(prefix + ".whole.txt", "w", encoding="utf-8") as f:
                f.write("".join(h + "\n" for h in sorted(hints)))
            cmd += ["--whole", prefix + ".whole.txt"]
        code, out, secs, rss = run(cmd)
        if code:
            tries.append({"piece": name, "inline_depth": depth, "emit_failed": True})
            return None
        emit = json.loads(out)
        emit.update({"seconds": round(secs, 2), "peak_rss_bytes": rss})
        return emit

    def _attempt(self, lo: int, hi: int, name: str, prefix: str, path: str, depth: int, hints: set[str], tries: list) -> str:
        emit = self._emit_chunk(lo, hi, name, prefix, path, depth, hints, tries)
        if emit is None:
            return "emit"
        threads, stack_mb = self.args.threads, self.args.stack_mb
        while True:
            cmd = [self.bookkeeper, "receipt", path, "--out", prefix]
            if self.need_kernel and self.nanoda:
                cmd += ["--nanoda", self.nanoda, "--threads", str(threads), "--stack-mb", str(stack_mb)]
            cap = self.args.mem_cap_gb + threads * stack_mb / 1024 if self.args.mem_cap_gb else None
            stopped: list[int] = []
            code, out, secs, _, err = run_logged(
                cmd,
                mem_cap_gb=cap,
                stack_gb=stack_mb / 1024 if threads == 1 else None,
                stopped=stopped,
            )
            try:
                receipt = json.loads(out)
            except ValueError:
                receipt = {"error": out[-300:]}
            how = _classify_receipt_outcome(code, receipt, stopped, err)
            tries.append(
                {
                    "piece": name,
                    "inline_depth": depth,
                    "hints": len(hints),
                    "threads": threads,
                    "stack_mb": stack_mb,
                    "ended": how,
                    "stopped_early": bool(stopped),
                    "emit": emit,
                    "receipt": receipt,
                    "receipt_exit": code,
                    "seconds": round(secs, 2),
                }
            )
            if how in ("accepted", "refused"):
                return how
            nxt = _next_resource_step(how, threads, stack_mb)
            if nxt is None:
                return "memory"
            threads, stack_mb = nxt

    def check(self, lo: int, hi: int, name: str, tries: list, level: int) -> list[str] | None:
        prefix, path = os.path.join(self.rdir, name), os.path.join(self.cdir, name + ".ndjson")
        hints = set(self.known)
        how = "refused"
        if not (self.args.max_decls and hi - lo > self.args.max_decls):
            how = self._attempt(lo, hi, name, prefix, path, self.ladder[0], hints, tries)
            rounds = 0
            while how == "refused" and self.hints_bin and rounds < self.args.hint_rounds:
                new = _ask_hints(self.hints_bin, prefix, path, self.args.threads, self.args.mem_cap_gb, hints, tries, True) - hints
                if not new:
                    new = _ask_hints(self.hints_bin, prefix, path, self.args.threads, self.args.mem_cap_gb, hints, tries, False) - hints
                if not new:
                    break
                hints |= new
                rounds += 1
                how = self._attempt(lo, hi, name, prefix, path, self.ladder[0], hints, tries)
            for depth in self.ladder[1:]:
                if how != "refused":
                    break
                how = self._attempt(lo, hi, name, prefix, path, depth, hints, tries)
        if not self.args.keep_chunks and os.path.exists(path):
            os.remove(path)
        if how == "accepted":
            return [name]
        if how == "emit" or hi - lo < 2 or level >= self.args.max_splits:
            return None
        mid = (lo + hi) // 2
        print(f"  {name}: {how} as one chunk; cutting declarations [{lo}, {hi}) in two", flush=True)
        left = self.check(lo, mid, name + "a", tries, level + 1)
        right = self.check(mid, hi, name + "b", tries, level + 1) if left else None
        return left + right if left and right else None


def chunks(args: argparse.Namespace) -> None:
    need_kernel = not args.no_kernel
    work_real = _checked_path(args.work)
    args.work = work_real
    if args.tables:
        args.tables = _checked_path(args.tables)
    splitter, bookkeeper = tool(args, "splitter"), tool(args, "bookkeeper")
    nanoda = tool(args, "nanoda") if need_kernel else None
    p = _read_json(os.path.join(work_real, "plan.json"))
    todo = _select_chunks(p["chunks"], args.shard, args.only)
    rdir, cdir = os.path.join(work_real, "receipts"), os.path.join(work_real, "chunks")
    os.makedirs(rdir, exist_ok=True)
    os.makedirs(cdir, exist_ok=True)
    tag = args.tag or (args.shard or "all").replace("/", "-of-")
    runner = _ChunkRunner(args, splitter, bookkeeper, nanoda, need_kernel)
    failed = 0
    deadline = time.time() + args.budget_minutes * 60 if args.budget_minutes else None
    with open(os.path.join(work_real, f"chunks-{tag}.jsonl"), "a", encoding="utf-8") as log:
        for c in todo:
            chunk_idx = _checked_nat(c["chunk"], upper=99_999)
            c_lo = _checked_nat(c["lo"])
            c_hi = _checked_nat(c["hi"])
            name = f"c{chunk_idx:05d}"
            if pieces(rdir, name, need_kernel):
                continue
            if deadline and time.time() > deadline:
                print(f"chunk {chunk_idx}: left for the next run (time budget)", flush=True)
                failed += 1
                continue
            row: dict = {"chunk": chunk_idx, "lo": c_lo, "hi": c_hi, "tries": []}
            parts = runner.check(c_lo, c_hi, name, row["tries"], 0)
            if parts and parts != [name]:
                _write_json(os.path.join(rdir, name + ".parts"), parts)
            row["ok"], row["pieces"] = bool(parts), parts
            log.write(json.dumps(row) + "\n")
            log.flush()
            t = row["tries"][-1] if row["tries"] else {}
            e, k = t.get("emit", {}), (t.get("receipt") or {}).get("kernel") or {}
            print(
                f"chunk {c['chunk']}: {'ok' if parts else 'FAILED'}  own {e.get('own_decl_lines')} "
                f"copied {e.get('copied_decl_lines')} assumed {e.get('stub_decl_lines')}  "
                f"{e.get('bytes', 0) / 1e6:.0f} MB  split {e.get('seconds')}s  "
                f"kernel {k.get('seconds', 0):.1f}s {k.get('peak_rss_bytes', 0) / 1e9:.2f} GB  "
                f"tries {len(row['tries'])}  pieces {len(parts or [])}",
                flush=True,
            )
            failed += 0 if parts else 1
    sys.exit(1 if failed else 0)


def bisect(args: argparse.Namespace) -> None:
    """Find one declaration in a chunk that the kernel refuses with statements only."""
    work_real = _checked_path(args.work)
    tables_real = _checked_path(args.tables)
    splitter, bookkeeper, nanoda = tool(args, "splitter"), tool(args, "bookkeeper"), tool(args, "nanoda")
    p = _read_json(os.path.join(work_real, "plan.json"))
    c = p["chunks"][_checked_nat(args.chunk, upper=99_999)]
    ddir = os.path.join(work_real, "bisect")
    os.makedirs(ddir, exist_ok=True)
    path, prefix = os.path.join(ddir, "x.ndjson"), os.path.join(ddir, "x")

    def refused(lo_idx: int, hi_idx: int, depth: int = 0) -> bool | None:
        code, _, _, _ = run(
            [
                splitter,
                "emit",
                tables_real,
                "--lo",
                str(int(lo_idx)),
                "--hi",
                str(int(hi_idx)),
                "--out",
                path,
                "--inline-depth",
                str(int(depth)),
            ]
        )
        if code:
            return None
        code2, out, _, _ = run(
            [bookkeeper, "receipt", path, "--out", prefix, "--nanoda", nanoda, "--threads", str(int(args.threads))],
            mem_cap_gb=args.mem_cap_gb,
        )
        if os.path.exists(path):
            os.remove(path)
        try:
            k = json.loads(out).get("kernel") or {}
        except ValueError:
            k = {}
        return False if code2 == 0 else (True if k.get("exit") == 101 else None)

    lo = _checked_nat(c["lo"])
    hi = _checked_nat(c["hi"])
    if hi <= lo:
        sys.exit("pipeline: empty or inverted chunk range in plan.json")
    if not refused(lo, hi):
        print("the chunk is not refused with statements only: nothing to look for")
        return
    for _step in range(32):
        if hi - lo <= 1:
            break
        mid = (lo + hi) // 2
        if refused(lo, mid):
            hi = mid
        elif refused(mid, hi):
            lo = mid
        else:
            break
    found = []
    for offset in (0, 1, 2, 3):
        decl_idx = lo + offset
        if decl_idx >= hi:
            break
        found.append(json.loads(run([splitter, "show", tables_real, "--decl", str(int(decl_idx))])[1]))
    result = {
        "chunk": int(args.chunk),
        "range": [lo, hi],
        "declarations": found,
        "passes_with_proofs_carried": {str(d): refused(lo, hi, d) is False for d in (1, 2)},
    }
    _write_json(os.path.join(work_real, f"bisect-{int(args.chunk)}.json"), result, indent=1)


def join(args: argparse.Namespace) -> None:
    work_real = _checked_path(args.work)
    p = _read_json(os.path.join(work_real, "plan.json"))
    rdir = _checked_path(os.path.join(work_real, "receipts"))
    need_kernel = not args.no_kernel
    found: list[tuple[int, list[str] | None]] = []
    for c in p["chunks"]:
        chunk_idx = _checked_nat(c["chunk"], upper=99_999)
        found.append((chunk_idx, pieces(rdir, f"c{chunk_idx:05d}", need_kernel)))
    missing = [n for n, parts in found if not parts]
    if missing:
        sys.exit(f"pipeline: {len(missing)} of {len(found)} chunks have no accepted receipt: {missing[:20]}")
    prefixes: list[str] = []
    for _, parts in found:
        if parts:
            for x in parts:
                clean_x = _clean_piece_name(x)
                if clean_x is None:
                    sys.exit(f"pipeline: invalid receipt piece name: {x!r}")
                pref = os.path.realpath(os.path.join(rdir, clean_x))
                if not pref.startswith(rdir + os.sep):
                    sys.exit("pipeline: receipt prefix outside receipts directory")
                prefixes.append(pref)
    cmd = [
        tool(args, "bookkeeper"),
        "join",
        "--permitted",
        args.permitted,
        "--out",
        os.path.join(work_real, "table.bin"),
        "--report",
        os.path.join(work_real, "report.json"),
    ]
    if args.targets:
        cmd += ["--targets", args.targets]
    if args.targets_file:
        cmd += ["--targets-file", args.targets_file]
    if args.all_theorems:
        cmd += ["--all-theorems"]
    if args.refuse_for_targets is not None:
        cmd += ["--refuse-for-targets", args.refuse_for_targets]
    if not need_kernel:
        cmd += ["--no-kernel"]
    if args.require_target_axioms:
        cmd += ["--require-target-axioms"]
    code, out, secs, rss = run(cmd + prefixes)
    r = json.loads(out)
    summary_keys = (
        "verdict",
        "reason",
        "chunks",
        "names",
        "table_digest",
        "classes",
        "axioms",
        "assumed_statements_matched",
        "refused_targets",
        "chunks_without_uses",
        "all_theorems",
    )
    print(json.dumps({k: r.get(k) for k in summary_keys if k in r}, indent=1))
    print(f"join: {secs:.1f}s, {rss / 1e6:.0f} MB")
    sys.exit(code)


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name in ("plan", "chunks", "join", "bisect"):
        s = sub.add_parser(name)
        s.add_argument("--work", required=True)
        s.add_argument("--tables")
        s.add_argument("--splitter")
        s.add_argument("--bookkeeper")
        s.add_argument("--nanoda")
    sub.choices["plan"].add_argument("--target-nodes", type=int, default=20_000_000)
    sub.choices["plan"].add_argument("--one-per-module-from", type=int)
    c = sub.choices["chunks"]
    c.add_argument("--shard")
    c.add_argument("--only")
    c.add_argument("--threads", type=int, default=4)
    c.add_argument("--stack-mb", type=int, default=256)
    c.add_argument("--inline-ladder", default="0,2,4")
    c.add_argument("--budget-minutes", type=float)
    c.add_argument("--mem-cap-gb", type=float)
    c.add_argument("--max-splits", type=int, default=4)
    c.add_argument("--hints-bin")
    c.add_argument("--hint-rounds", type=int, default=12)
    c.add_argument("--max-decls", type=int)
    c.add_argument("--tag")
    c.add_argument("--keep-chunks", action="store_true")
    c.add_argument("--no-kernel", action="store_true")
    bs = sub.choices["bisect"]
    bs.add_argument("--chunk", type=int, required=True)
    bs.add_argument("--threads", type=int, default=4)
    bs.add_argument("--mem-cap-gb", type=float)
    j = sub.choices["join"]
    j.add_argument("--permitted", default="propext,Classical.choice,Quot.sound")
    j.add_argument("--targets")
    j.add_argument("--targets-file")
    j.add_argument("--all-theorems", action="store_true")
    j.add_argument("--refuse-for-targets")
    j.add_argument("--require-target-axioms", action="store_true")
    j.add_argument("--no-kernel", action="store_true")
    return ap


def main(argv: list[str] | None = None) -> None:
    args = build_parser().parse_args(argv)
    {"plan": plan, "chunks": chunks, "join": join, "bisect": bisect}[args.cmd](args)


if __name__ == "__main__":
    main()
