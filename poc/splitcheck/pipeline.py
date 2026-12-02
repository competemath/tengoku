#!/usr/bin/env python3
"""Drive a split check: plan the chunks, then for each one emit it, have a kernel check it and take a receipt.

    pipeline.py plan   --tables T --work W --target-nodes N
    pipeline.py chunks --tables T --work W --nanoda BIN [--shard i/n] [--threads 4] [--inline-ladder 0,2,4]
    pipeline.py join   --work W --permitted propext,Classical.choice,Quot.sound [--targets a,b]

`chunks` can run on several machines at once (--shard), in any order; `join` needs all the receipts.
Nothing in this file is trusted: the verdict is the bookkeeper's.
"""
import argparse
import json
import os
import subprocess
import sys
import time


def run(cmd, **kw):
    """Run a command; return (exit code, stdout, seconds, peak RSS in bytes)."""
    start = time.time()
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True, **kw)
    out = p.stdout.read()
    _, status, ru = os.wait4(p.pid, 0)
    p.returncode = os.waitstatus_to_exitcode(status)
    rss = ru.ru_maxrss if sys.platform == "darwin" else ru.ru_maxrss * 1024
    return p.returncode, out, time.time() - start, rss


def tool(args, name):
    path = getattr(args, name) or os.environ.get(name.upper())
    if not path:
        sys.exit(f"pipeline: give --{name} or set ${name.upper()}")
    return path


def plan(args):
    os.makedirs(args.work, exist_ok=True)
    code, out, _, _ = run([tool(args, "splitter"), "plan", args.tables, "--target-nodes", str(args.target_nodes)])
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
    splitter, bookkeeper, nanoda = tool(args, "splitter"), tool(args, "bookkeeper"), tool(args, "nanoda")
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
    log = open(os.path.join(args.work, f"chunks-{(args.shard or 'all').replace('/', '-of-')}.jsonl"), "a")
    failed = 0
    deadline = time.time() + args.budget_minutes * 60 if args.budget_minutes else None
    for c in todo:
        prefix = os.path.join(rdir, f"c{c['chunk']:05d}")
        if os.path.exists(prefix + ".json") and json.load(open(prefix + ".json")).get("kernel", {}).get("ok"):
            continue  # already has an accepted receipt: resumable
        if deadline and time.time() > deadline:
            print(f"chunk {c['chunk']}: left for the next run (time budget)", flush=True)
            failed += 1
            continue
        path = os.path.join(cdir, f"c{c['chunk']:05d}.ndjson")
        row = {"chunk": c["chunk"], "lo": c["lo"], "hi": c["hi"], "tries": []}
        ok = False
        # A kernel now and then needs a theorem's proof, not just its statement. Then: same chunk again,
        # with the proofs of the theorems it uses carried along, two levels deep, then four.
        for depth in [int(x) for x in args.inline_ladder.split(",")]:
            code, out, secs, rss = run([splitter, "emit", args.tables, "--lo", str(c["lo"]), "--hi", str(c["hi"]), "--out", path, "--inline-depth", str(depth)])
            if code:
                row["tries"].append({"inline_depth": depth, "emit_failed": True})
                break
            emit = json.loads(out)
            emit.update({"seconds": round(secs, 2), "peak_rss_bytes": rss})
            cmd = [bookkeeper, "receipt", path, "--out", prefix, "--nanoda", nanoda, "--threads", str(args.threads)]
            if args.stack_mb:
                cmd += ["--stack-mb", str(args.stack_mb)]
            code, out, secs, rss = run(cmd)
            try:
                receipt = json.loads(out)
            except ValueError:
                receipt = {"error": out[-300:]}
            row["tries"].append({"inline_depth": depth, "emit": emit, "receipt": receipt, "receipt_exit": code, "seconds": round(secs, 2)})
            if code == 0:
                ok = True
                break
        if not args.keep_chunks and os.path.exists(path):
            os.remove(path)
        row["ok"] = ok
        log.write(json.dumps(row) + "\n")
        log.flush()
        t = row["tries"][-1]
        e, k = t.get("emit", {}), t.get("receipt", {}).get("kernel") or {}
        print(
            f"chunk {c['chunk']}: {'ok' if ok else 'FAILED'}  own {e.get('own_decl_lines')} copied {e.get('copied_decl_lines')} assumed {e.get('stub_decl_lines')}"
            f"  {e.get('bytes', 0) / 1e6:.0f} MB  split {e.get('seconds')}s  kernel {k.get('seconds', 0):.1f}s {k.get('peak_rss_bytes', 0) / 1e9:.2f} GB"
            f"  tries {len(row['tries'])}",
            flush=True,
        )
        failed += 0 if ok else 1
    sys.exit(1 if failed else 0)


def join(args):
    p = json.load(open(os.path.join(args.work, "plan.json")))
    prefixes = [os.path.join(args.work, "receipts", f"c{c['chunk']:05d}") for c in p["chunks"]]
    missing = [x for x in prefixes if not os.path.exists(x + ".json")]
    if missing:
        sys.exit(f"pipeline: {len(missing)} of {len(prefixes)} chunks have no receipt, e.g. {os.path.basename(missing[0])}")
    cmd = [tool(args, "bookkeeper"), "join", "--permitted", args.permitted, "--out", os.path.join(args.work, "table.bin"), "--report", os.path.join(args.work, "report.json")]
    if args.targets:
        cmd += ["--targets", args.targets]
    code, out, secs, rss = run(cmd + prefixes)
    r = json.loads(out)
    print(json.dumps({k: r[k] for k in ("verdict", "reason", "chunks", "names", "classes", "axioms", "assumed_statements_matched", "targets")}, indent=1))
    print(f"join: {secs:.1f}s, {rss / 1e6:.0f} MB")
    sys.exit(code)


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name in ("plan", "chunks", "join"):
        s = sub.add_parser(name)
        s.add_argument("--work", required=True)
        s.add_argument("--tables")
        s.add_argument("--splitter")
        s.add_argument("--bookkeeper")
        s.add_argument("--nanoda")
    sub.choices["plan"].add_argument("--target-nodes", type=int, default=20_000_000)
    c = sub.choices["chunks"]
    c.add_argument("--shard", help="i/n: only the chunks whose number is i modulo n")
    c.add_argument("--only", help="comma-separated chunk numbers, or first, q1, mid, q3, last")
    c.add_argument("--threads", type=int, default=4)
    c.add_argument("--stack-mb", type=int)
    c.add_argument("--inline-ladder", default="0,2,4", help="how many levels of used theorems travel with their proofs: first try, then each retry")
    c.add_argument("--budget-minutes", type=float, help="stop starting new chunks after this long")
    c.add_argument("--keep-chunks", action="store_true")
    j = sub.choices["join"]
    j.add_argument("--permitted", default="propext,Classical.choice,Quot.sound")
    j.add_argument("--targets")
    args = ap.parse_args()
    {"plan": plan, "chunks": chunks, "join": join}[args.cmd](args)


if __name__ == "__main__":
    main()
