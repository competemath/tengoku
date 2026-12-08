#!/usr/bin/env python3
"""Drive a split check: plan the chunks, then for each one emit it, have a kernel check it and take a receipt.

    pipeline.py plan   --tables T --work W --target-nodes N
    pipeline.py chunks --tables T --work W --nanoda BIN [--shard i/n] [--threads 4] [--inline-ladder 0,2,4]
    pipeline.py join   --work W --permitted propext,Classical.choice,Quot.sound [--targets a,b]

`chunks --no-kernel` / `join --no-kernel` make a challenge table (fingerprints only, nothing checked): used by the
stepper rung (stress/run_case.py) to record what the original source states; it is never a verdict.
`chunks` can run on several machines at once (--shard or --only), in any order; `join` needs all the receipts.
A chunk the kernel cannot finish within --mem-cap-gb is cut in two and each half checked on its own.
Nothing in this file is trusted: the verdict is the bookkeeper's.
"""
import argparse
import json
import os
import subprocess
import sys
import time


def run(cmd, mem_cap_gb=None, stack_gb=None, watch=None, **kw):
    """Run a command; return (exit code, stdout, seconds, peak RSS in bytes).

    mem_cap_gb limits the address space of the command and of what it starts (Linux), so a run that needs more
    memory than the machine has fails on its own instead of taking the machine down with it.
    """
    start = time.time()
    if mem_cap_gb and sys.platform.startswith("linux"):
        import resource

        cap = int(mem_cap_gb * (1 << 30))
        stack = int(stack_gb * (1 << 30)) if stack_gb else None

        def limits():
            resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
            if stack:  # a kernel that checks on its main thread takes its stack from here
                hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
                resource.setrlimit(resource.RLIMIT_STACK, (stack if hard == resource.RLIM_INFINITY else min(stack, hard), hard))

        kw["preexec_fn"] = limits
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True, **kw)
    if watch:
        watch(p)
    out = p.stdout.read()
    _, status, ru = os.wait4(p.pid, 0)
    p.returncode = os.waitstatus_to_exitcode(status)
    rss = ru.ru_maxrss if sys.platform == "darwin" else ru.ru_maxrss * 1024
    return p.returncode, out, time.time() - start, rss


def stop_at_refusal(p, err_fd, over, stopped):
    """Ends a `bookkeeper receipt` (the process p) soon after its kernel has refused a declaration.

    nanoda's other threads go on to the end of the chunk before it exits with 101, though the outcome is settled
    from the first panic on (Riemann's chunk 28, 12-08: 44 minutes for a refusal of one of the first definitions).
    Only the kernel is killed. The bookkeeper then writes a receipt that says the check did not succeed, so being
    wrong here can only cost another try, never pass anything."""
    at, tail = 0, b""
    while not over.wait(1):
        b = os.pread(err_fd, 1 << 16, at)  # pread: the place in the file is shared with the processes writing it
        at += len(b)
        tail = tail[-64:] + b
        if b"panicked at" in tail:
            for k in subprocess.run(["pgrep", "-P", str(p.pid)], capture_output=True, text=True).stdout.split():
                if over.is_set():
                    return
                try:
                    os.kill(int(k), 9)
                    stopped.append(int(k))
                except OSError:
                    pass
            return


def run_logged(cmd, mem_cap_gb=None, stack_gb=None, env=None, stopped=None):
    """As run(), with the command's stderr kept: returns (exit code, stdout, seconds, peak RSS, last of stderr).
    With a list `stopped`, the command is a `bookkeeper receipt` whose kernel is stopped at its first refusal (the
    list then holds its process id)."""
    import tempfile
    import threading

    with tempfile.TemporaryFile(mode="w+", errors="replace") as err:
        over, threads = threading.Event(), []

        def watch(p):
            threads.append(threading.Thread(target=stop_at_refusal, args=(p, err.fileno(), over, stopped), daemon=True))
            threads[0].start()

        code, out, secs, rss = run(cmd, mem_cap_gb=mem_cap_gb, stack_gb=stack_gb, watch=None if stopped is None else watch, stderr=err, env=env)
        over.set()
        for th in threads:
            th.join()
        err.seek(0, os.SEEK_END)
        err.seek(max(0, err.tell() - 4000))
        tail = err.read()
    sys.stderr.write(tail[-1500:])
    return code, out, secs, rss, tail


def accepted(prefix, need_kernel=True):
    """A receipt a kernel accepted. With need_kernel=False (the --no-kernel mode: fingerprints only, for a
    challenge table that is never checked) any well-formed receipt counts, with its entries file next to it."""
    if not need_kernel:
        try:
            return json.load(open(prefix + ".json")).get("format") == "splitcheck-receipt/1" and os.path.exists(prefix + ".bin")
        except (OSError, ValueError, AttributeError):
            return False
    try:
        return bool(json.load(open(prefix + ".json")).get("kernel", {}).get("ok"))
    except (OSError, ValueError):
        return False


def pieces(rdir, name, need_kernel=True):
    """The receipts that stand for one planned chunk, in order: the chunk's own, or those of the pieces it was cut into."""
    if accepted(os.path.join(rdir, name), need_kernel):
        return [name]
    try:
        parts = json.load(open(os.path.join(rdir, name + ".parts")))
    except (OSError, ValueError):
        return None
    return parts if parts and all(accepted(os.path.join(rdir, x), need_kernel) for x in parts) else None


def gather(sources, dest):
    """Copy accepted receipts from earlier runs into dest/receipts. A chunk that was tried several times has
    several receipts under one name; only an accepted one is taken, header and entries from the same attempt.

    Each source is a folder to search: every `w` folder with a `receipts` folder in it, however deep (artifact
    tools unpack one artifact sometimes into its own folder and sometimes not). This run's own receipts come
    before those carried over from earlier runs."""
    import glob
    import shutil

    found = []
    for root in sources:
        found += [os.path.dirname(p) for p in glob.glob(os.path.join(root, "**", "receipts"), recursive=True) if os.path.basename(os.path.dirname(p)) == "w"]
    sources = sorted(set(found), key=lambda p: ("prior" in p, p))
    print(f"gathering receipts from {len(sources)} folder(s)", file=sys.stderr)
    rdir = os.path.join(dest, "receipts")
    os.makedirs(rdir, exist_ok=True)
    parts_files = []
    for src in sources:
        for extra in glob.glob(os.path.join(src, "plan.json")) + glob.glob(os.path.join(src, "chunks-*.jsonl")):
            if not os.path.exists(os.path.join(dest, os.path.basename(extra))):
                shutil.copy(extra, dest)
        for header in sorted(glob.glob(os.path.join(src, "receipts", "*.json"))):
            name = os.path.basename(header)[: -len(".json")]
            if name.endswith(".kernel") or accepted(os.path.join(rdir, name)) or not accepted(header[: -len(".json")]):
                continue
            for ext in (".json", ".bin", ".uses.bin"):
                if ext == ".uses.bin" and not os.path.exists(header[: -len(".json")] + ext):
                    continue  # a receipt from before uses lists: its targets' axioms are reported unknown
                shutil.copy(header[: -len(".json")] + ext, os.path.join(rdir, name + ext))
        parts_files += glob.glob(os.path.join(src, "receipts", "*.parts"))
    for pf in parts_files:  # a chunk cut into pieces counts only if every piece made it
        name = os.path.basename(pf)[: -len(".parts")]
        if not accepted(os.path.join(rdir, name)) and all(accepted(os.path.join(rdir, x)) for x in json.load(open(pf))):
            shutil.copy(pf, rdir)


def tool(args, name):
    path = getattr(args, name) or os.environ.get(name.upper())
    if not path:
        sys.exit(f"pipeline: give --{name} or set ${name.upper()}")
    return path


def plan(args):
    os.makedirs(args.work, exist_ok=True)
    cmd = [tool(args, "splitter"), "plan", args.tables, "--target-nodes", str(args.target_nodes)]
    if args.one_per_module_from is not None:
        cmd += ["--one-per-module-from", str(args.one_per_module_from)]
    code, out, _, _ = run(cmd)
    if code:
        sys.exit("pipeline: plan failed")
    with open(os.path.join(args.work, "plan.json"), "w") as f:
        f.write(out)
    p = json.loads(out)
    print(f"{len(p['chunks'])} chunks for {p['decl_lines']} declaration lines, {p['exprs']} expression nodes")
    # A chunk far over the target is one declaration too big to cut: the case splitting cannot help.
    for c in sorted(p["chunks"], key=lambda c: -c["own_nodes"])[:5]:
        print(f"  largest: chunk {c['chunk']}: {c['own_nodes']} nodes in {c['hi'] - c['lo']} declaration lines")


def chunks(args):
    # --no-kernel: receipts with fingerprints only (`bookkeeper receipt` without --nanoda), for a challenge table
    # whose declarations are never checked; no checker is needed or run, so nothing is ever refused.
    need_kernel = not args.no_kernel
    splitter, bookkeeper = tool(args, "splitter"), tool(args, "bookkeeper")
    nanoda = tool(args, "nanoda") if need_kernel else None
    p = json.load(open(os.path.join(args.work, "plan.json")))
    todo = p["chunks"]
    if args.shard:
        i, n = (int(x) for x in args.shard.split("/"))
        todo = [c for c in todo if c["chunk"] % n == i]
    if args.only:
        n = len(p["chunks"])
        named = {"first": 0, "q1": n // 4, "mid": n // 2, "q3": 3 * n // 4, "last": n - 1}
        wanted = {named[x] if x in named else int(x) for x in args.only.split(",")}
        todo = [c for c in todo if c["chunk"] in wanted]
    rdir, cdir = os.path.join(args.work, "receipts"), os.path.join(args.work, "chunks")
    os.makedirs(rdir, exist_ok=True)
    os.makedirs(cdir, exist_ok=True)
    tag = args.tag or (args.shard or "all").replace("/", "-of-")
    log = open(os.path.join(args.work, f"chunks-{tag}.jsonl"), "a")
    ladder = [int(x) for x in args.inline_ladder.split(",")]
    hints_bin = args.hints_bin or os.environ.get("NANODA_HINTS_BIN")
    # hints learned from earlier runs (SPLITCHECK_KNOWN_HINTS=0: start from nothing)
    known_file = os.path.join(os.path.dirname(os.path.abspath(__file__)), "hints", "known.txt")
    known = set()
    if need_kernel and os.environ.get("SPLITCHECK_KNOWN_HINTS") != "0" and os.path.exists(known_file):
        known = {x.strip() for x in open(known_file) if x.strip() and not x.startswith("#")}

    def check(lo, hi, name, tries, level):
        """Check declarations [lo, hi) as one chunk; if that cannot be done, as two halves. Returns receipt names."""
        prefix, path = os.path.join(rdir, name), os.path.join(cdir, name + ".ndjson")
        hints = set(known)  # theorems whose proofs travel with this chunk because a kernel reached for them

        def emit_chunk(depth):
            """Emit the chunk. Returns the splitter's account of it, or None."""
            cmd = [splitter, "emit", args.tables, "--lo", str(lo), "--hi", str(hi), "--out", path, "--inline-depth", str(depth)]
            if hints:
                with open(prefix + ".whole.txt", "w") as f:
                    f.write("".join(h + "\n" for h in sorted(hints)))
                cmd += ["--whole", prefix + ".whole.txt"]
            code, out, secs, rss = run(cmd)
            if code:
                tries.append({"piece": name, "inline_depth": depth, "emit_failed": True})
                return None
            emit = json.loads(out)
            emit.update({"seconds": round(secs, 2), "peak_rss_bytes": rss})
            return emit

        def attempt(depth):
            """Emit the chunk and have the unmodified kernel check it. Returns how that ended."""
            emit = emit_chunk(depth)
            if emit is None:
                return "emit"
            # Three ways a kernel run ends without a verdict, each with its own remedy:
            #   it says no (exit 101)            -> ask which proofs it reached for and carry those; then the ladder
            #   its stack overflows (deep terms) -> the same run with a larger stack
            #   it is stopped for memory         -> one declaration at a time; after that the chunk is cut in two
            threads, stack_mb = args.threads, args.stack_mb
            while True:
                if need_kernel:
                    cmd = [bookkeeper, "receipt", path, "--out", prefix, "--nanoda", nanoda, "--threads", str(threads), "--stack-mb", str(stack_mb)]
                else:
                    cmd = [bookkeeper, "receipt", path, "--out", prefix]
                # the cap is on memory in use; stacks are address space that is mostly never touched
                cap = args.mem_cap_gb + threads * stack_mb / 1024 if args.mem_cap_gb else None
                stopped = []
                code, out, secs, rss, err = run_logged(cmd, mem_cap_gb=cap, stack_gb=stack_mb / 1024 if threads == 1 else None, stopped=stopped)
                try:
                    receipt = json.loads(out)
                except ValueError:
                    receipt = {"error": out[-300:]}
                k = receipt.get("kernel") or {}
                how = "accepted" if code == 0 else "refused" if k.get("exit") == 101 or stopped else "stack" if "stack overflow" in err or "overflowed its stack" in err else "memory"
                tries.append({"piece": name, "inline_depth": depth, "hints": len(hints), "threads": threads, "stack_mb": stack_mb, "ended": how, "stopped_early": bool(stopped), "emit": emit, "receipt": receipt, "receipt_exit": code, "seconds": round(secs, 2)})
                if how in ("accepted", "refused"):
                    return how
                print(f"  {name}: no verdict at depth {depth} ({how}; {threads} thread(s), {stack_mb} MB stack, peak {k.get('peak_rss_bytes', 0) / 1e9:.2f} GB)", flush=True)
                if how == "stack" and stack_mb < 1024:
                    stack_mb = 1024
                elif how == "stack" and stack_mb < 8192:
                    threads, stack_mb = 1, 8192
                elif how == "memory" and threads > 1:
                    threads = 1
                else:
                    return "memory"

        def times():
            """Where does this chunk's time go? (an experiment's question: SPLITCHECK_TIME=1; the verdict is already in)"""
            cfg = prefix + ".hints.json"
            json.dump({"export_file_path": path, "use_stdin": False, "num_threads": args.threads, "stack_size_bytes": 1 << 30, "unsafe_permit_all_axioms": True,
                       "unpermitted_axiom_hard_error": False, "nat_extension": True, "string_extension": True, "print_success_message": True}, open(cfg, "w"))
            code, out, secs, rss, err = run_logged([hints_bin, cfg], mem_cap_gb=args.mem_cap_gb + args.threads if args.mem_cap_gb else None, env=dict(os.environ, NANODA_HINTS="time"))
            lines = [x.split("\t") for x in out.splitlines()]
            slow = sorted(([float(x[1]), x[2], x[3]] for x in lines if x[0] == "TIME"), reverse=True)
            total = {x[1]: [float(x[2]), int(x[3])] for x in lines if x[0] == "TOTAL"}
            json.dump({"lo": lo, "hi": hi, "seconds": secs, "exit": code, "totals": total, "slow": slow}, open(prefix + ".times.json", "w"))
            print(f"  {name}: times: {secs:.0f} s on the clock; summed over threads {total}; {len(slow)} declarations of 2 s or more, {sum(s[0] for s in slow):.0f} s", flush=True)
            for s in slow[:25]:
                print(f"    {s[0]:.1f} s  {s[1]}  {s[2]}", flush=True)

        def ask(soon=False):
            """The hints pass (untrusted) on the chunk as last emitted: which theorems' proofs did the kernel reach for?
            With soon, it ends not long after its first refusal, and may miss later ones."""
            cfg = prefix + ".hints.json"
            json.dump({"export_file_path": path, "use_stdin": False, "num_threads": args.threads, "stack_size_bytes": 1 << 30, "unsafe_permit_all_axioms": True,
                       "unpermitted_axiom_hard_error": False, "nat_extension": True, "string_extension": True, "print_success_message": True}, open(cfg, "w"))
            cap = args.mem_cap_gb + args.threads if args.mem_cap_gb else None
            code, out, secs, rss, err = run_logged([hints_bin, cfg], mem_cap_gb=cap, env=dict(os.environ, NANODA_HINTS="soon" if soon else "1"))
            found = {line.split("\t", 1)[1] for line in out.splitlines() if line.startswith("HINT\t")}
            refused = next((int(line.split("\t")[1]) for line in out.splitlines() if line.startswith("REFUSED\t")), None)
            who = [line.split("\t", 1)[1][:2000] for line in out.splitlines() if line.startswith("WHO\t")][:50]
            tries.append({"piece": name, "hints_pass": True, "soon": soon, "named": len(found), "new": len(found - hints), "refused_declarations": refused, "who": who, "exit": code, "seconds": round(secs, 2), "peak_rss_bytes": rss})
            for w in who[:5]:
                print(f"  {name}: refused: {w[:400]}", flush=True)
            return found

        how = "refused"
        if not (args.max_decls and hi - lo > args.max_decls):
            how = attempt(ladder[0])
            rounds = 0
            # A kernel that says no may only be missing a proof it was given as a bare statement. Ask, carry
            # exactly what it reached for, and try again, for as long as it keeps naming something new.
            while how == "refused" and hints_bin and rounds < args.hint_rounds:
                new = ask(soon=True) - hints or ask() - hints
                if not new:
                    break
                hints |= new
                rounds += 1
                how = attempt(ladder[0])
            for depth in ladder[1:]:
                if how != "refused":
                    break
                how = attempt(depth)
        if how == "accepted" and hints_bin and os.environ.get("SPLITCHECK_TIME") == "1":
            times()
        if os.path.exists(path):
            os.remove(path)
        if how == "accepted":
            return [name]
        if how == "emit" or hi - lo < 2 or level >= args.max_splits:
            return None
        mid = (lo + hi) // 2
        print(f"  {name}: {how} as one chunk; cutting declarations [{lo}, {hi}) in two", flush=True)
        left = check(lo, mid, name + "a", tries, level + 1)
        right = check(mid, hi, name + "b", tries, level + 1) if left else None
        return left + right if left and right else None

    failed = 0
    deadline = time.time() + args.budget_minutes * 60 if args.budget_minutes else None
    for c in todo:
        name = f"c{c['chunk']:05d}"
        if pieces(rdir, name, need_kernel):
            continue  # already has accepted receipts: resumable
        if deadline and time.time() > deadline:
            print(f"chunk {c['chunk']}: left for the next run (time budget)", flush=True)
            failed += 1
            continue
        row = {"chunk": c["chunk"], "lo": c["lo"], "hi": c["hi"], "tries": []}
        parts = check(c["lo"], c["hi"], name, row["tries"], 0)
        if parts and parts != [name]:
            json.dump(parts, open(os.path.join(rdir, name + ".parts"), "w"))
        row["ok"], row["pieces"] = bool(parts), parts
        log.write(json.dumps(row) + "\n")
        log.flush()
        t = row["tries"][-1]
        e, k = t.get("emit", {}), t.get("receipt", {}).get("kernel") or {}
        print(
            f"chunk {c['chunk']}: {'ok' if parts else 'FAILED'}  own {e.get('own_decl_lines')} copied {e.get('copied_decl_lines')} assumed {e.get('stub_decl_lines')}"
            f"  {e.get('bytes', 0) / 1e6:.0f} MB  split {e.get('seconds')}s  kernel {k.get('seconds', 0):.1f}s {k.get('peak_rss_bytes', 0) / 1e9:.2f} GB"
            f"  tries {len(row['tries'])}  pieces {len(parts or [])}",
            flush=True,
        )
        failed += 0 if parts else 1
    sys.exit(1 if failed else 0)


def bisect(args):
    """Find one declaration in a chunk that the kernel refuses when it is given statements only, and say what it uses.

    A diagnostic for chunks that pass only with proofs carried along: which declaration needs a proof, and of what?
    """
    splitter, bookkeeper, nanoda = tool(args, "splitter"), tool(args, "bookkeeper"), tool(args, "nanoda")
    p = json.load(open(os.path.join(args.work, "plan.json")))
    c = p["chunks"][args.chunk]
    ddir = os.path.join(args.work, "bisect")
    os.makedirs(ddir, exist_ok=True)
    path, prefix = os.path.join(ddir, "x.ndjson"), os.path.join(ddir, "x")

    def refused(lo, hi, depth=0):
        """True if the kernel says no (exit 101), False if it accepts, None if the check could not finish."""
        code, out, secs, _ = run([splitter, "emit", args.tables, "--lo", str(lo), "--hi", str(hi), "--out", path, "--inline-depth", str(depth)])
        if code:
            return None
        code, out, secs2, _ = run([bookkeeper, "receipt", path, "--out", prefix, "--nanoda", nanoda, "--threads", str(args.threads)], mem_cap_gb=args.mem_cap_gb)
        os.remove(path)
        try:
            k = json.loads(out).get("kernel") or {}
        except ValueError:
            k = {}
        verdict = False if code == 0 else (True if k.get("exit") == 101 else None)
        print(f"  [{lo}, {hi}) depth {depth}: {'refused' if verdict else 'accepted' if verdict is False else 'did not finish'}  ({secs + secs2:.0f} s)", flush=True)
        return verdict

    lo, hi = c["lo"], c["hi"]
    if not refused(lo, hi):
        print("the chunk is not refused with statements only: nothing to look for")
        return
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if refused(lo, mid):
            hi = mid
        elif refused(mid, hi):
            lo = mid
        else:
            print("each half passes on its own, the whole does not: stopping at this range")
            break
    found = []
    for d in range(lo, min(hi, lo + 4)):
        _, out, _, _ = run([splitter, "show", args.tables, "--decl", str(d)])
        found.append(json.loads(out))
    result = {"chunk": args.chunk, "range": [lo, hi], "declarations": found, "passes_with_proofs_carried": {}}
    for depth in (1, 2):
        result["passes_with_proofs_carried"][str(depth)] = refused(lo, hi, depth) is False
    json.dump(result, open(os.path.join(args.work, f"bisect-{args.chunk}.json"), "w"), indent=1)
    for d in found:
        print(f"refused with statements only: {d['kind']} {', '.join(d['names'])}")
        print(f"  theorems it uses directly ({len(d['theorems_used_directly'])}): {', '.join(d['theorems_used_directly'][:60])}")
        print(f"  other constants it uses directly ({len(d['other_constants_used_directly'])}): {', '.join(d['other_constants_used_directly'][:60])}")
    print(f"passes with proofs carried one level deep: {result['passes_with_proofs_carried']['1']}; two levels: {result['passes_with_proofs_carried']['2']}")


def join(args):
    p = json.load(open(os.path.join(args.work, "plan.json")))
    rdir = os.path.join(args.work, "receipts")
    need_kernel = not args.no_kernel
    found = [(c["chunk"], pieces(rdir, f"c{c['chunk']:05d}", need_kernel)) for c in p["chunks"]]
    missing = [n for n, parts in found if not parts]
    if missing:
        sys.exit(f"pipeline: {len(missing)} of {len(found)} chunks have no accepted receipt: {missing[:20]}")
    prefixes = [os.path.join(rdir, x) for _, parts in found for x in parts]
    cmd = [tool(args, "bookkeeper"), "join", "--permitted", args.permitted, "--out", os.path.join(args.work, "table.bin"), "--report", os.path.join(args.work, "report.json")]
    if args.targets:
        cmd += ["--targets", args.targets]
    if not need_kernel:
        cmd += ["--no-kernel"]  # a challenge table: its report says "kernel": {"required": false}
    if args.require_target_axioms:
        cmd += ["--require-target-axioms"]  # refuse a target whose axioms cannot be traced (sorryAx is refused anyway)
    code, out, secs, rss = run(cmd + prefixes)
    r = json.loads(out)
    print(json.dumps({k: r[k] for k in ("verdict", "reason", "chunks", "names", "table_digest", "classes", "axioms", "assumed_statements_matched", "targets")}, indent=1))
    print(f"join: {secs:.1f}s, {rss / 1e6:.0f} MB")
    sys.exit(code)


def main():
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
    sub.choices["plan"].add_argument("--one-per-module-from", type=int, help="from this module of the ingest list on, each module is its own chunk")
    c = sub.choices["chunks"]
    c.add_argument("--shard", help="i/n: only the chunks whose number is i modulo n")
    c.add_argument("--only", help="comma-separated chunk numbers, or first, q1, mid, q3, last")
    c.add_argument("--threads", type=int, default=4)
    c.add_argument("--stack-mb", type=int, default=256, help="kernel stack per thread to start with (raised by itself on overflow)")
    c.add_argument("--inline-ladder", default="0,2,4", help="how many levels of used theorems travel with their proofs: first try, then each retry")
    c.add_argument("--budget-minutes", type=float, help="stop starting new chunks after this long")
    c.add_argument("--mem-cap-gb", type=float, help="memory limit for one kernel run; over it, the chunk is cut in two")
    c.add_argument("--max-splits", type=int, default=4, help="how many times a chunk may be cut in two")
    c.add_argument("--hints-bin", help="the patched, untrusted nanoda that names the proofs a check reached for (or $NANODA_HINTS_BIN)")
    c.add_argument("--hint-rounds", type=int, default=12, help="how many times a refused chunk may be re-cut with newly named proofs")
    c.add_argument("--max-decls", type=int, help="cut any chunk with more declaration lines than this without trying it whole")
    c.add_argument("--tag", help="names this run's log file")
    c.add_argument("--keep-chunks", action="store_true")
    c.add_argument("--no-kernel", action="store_true", help="fingerprints only, no checker: receipts for a challenge table that is never checked")
    bs = sub.choices["bisect"]
    bs.add_argument("--chunk", type=int, required=True)
    bs.add_argument("--threads", type=int, default=4)
    bs.add_argument("--mem-cap-gb", type=float)
    j = sub.choices["join"]
    j.add_argument("--permitted", default="propext,Classical.choice,Quot.sound")
    j.add_argument("--targets")
    j.add_argument("--require-target-axioms", action="store_true", help="refuse a target whose axioms cannot be traced (a receipt without a uses list)")
    j.add_argument("--no-kernel", action="store_true", help="join receipts that carry no kernel verdict (`bookkeeper join --no-kernel`): a challenge table, never a verdict")
    args = ap.parse_args()
    {"plan": plan, "chunks": chunks, "join": join, "bisect": bisect}[args.cmd](args)


if __name__ == "__main__":
    main()
