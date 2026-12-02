#!/usr/bin/env python3
"""Turn a split-check work directory into a readable summary and, for a finished run, into records.

    report.py shard  --work W [--time FILE --label TEXT]     per-chunk table (markdown, stdout)
    report.py whole  --time FILE --label TEXT                one line for a whole-export baseline
    report.py record --work W --cfg run.json --compare compare.json --out DIR
"""
import argparse
import glob
import json
import os
import re
import sys


def gnu_time(path):
    """Wall seconds, CPU seconds and peak RSS bytes from a `/usr/bin/time -v` file."""
    t = open(path).read()
    wall = re.search(r"Elapsed \(wall clock\) time.*?: (?:(\d+):)?(\d+):([\d.]+)", t)
    secs = int(wall.group(1) or 0) * 3600 + int(wall.group(2)) * 60 + float(wall.group(3))
    cpu = float(re.search(r"User time \(seconds\): ([\d.]+)", t).group(1)) + float(re.search(r"System time \(seconds\): ([\d.]+)", t).group(1))
    rss = int(re.search(r"Maximum resident set size \(kbytes\): (\d+)", t).group(1)) * 1024
    return secs, cpu, rss


def gb(n):
    return f"{n / 1e9:.2f} GB"


def rows(work):
    out = {}
    for path in sorted(glob.glob(os.path.join(work, "chunks-*.jsonl"))):
        for line in open(path):
            r = json.loads(line)
            out[r["chunk"]] = r  # a later line for the same chunk is a retry
    return [out[k] for k in sorted(out)]


def shard(args):
    rs = rows(args.work)
    if args.time:
        secs, cpu, rss = gnu_time(args.time)
        print(f"**{args.label}**: {secs / 60:.1f} min, peak memory {gb(rss)}\n")
    print("| chunk | result | own | copied | assumed | size | split | kernel + bookkeeper | kernel peak | bookkeeper peak | tries |")
    print("|---|---|---|---|---|---|---|---|---|---|---|")
    tot = {"bytes": 0, "secs": 0.0, "rss": 0, "ok": 0, "split": 0.0}
    for r in rs:
        t = r["tries"][-1]
        e, rc = t.get("emit", {}), t.get("receipt", {})
        k, b = rc.get("kernel") or {}, rc.get("bookkeeper") or {}
        tot["bytes"] += e.get("bytes", 0)
        tot["secs"] += sum(x.get("seconds", 0) for x in r["tries"])
        tot["split"] += sum(x.get("emit", {}).get("seconds", 0) for x in r["tries"])
        tot["rss"] = max(tot["rss"], k.get("peak_rss_bytes", 0))
        tot["ok"] += 1 if r["ok"] else 0
        print(
            f"| {r['chunk']} | {'ok' if r['ok'] else '**FAILED**'} | {e.get('own_decl_lines')} | {e.get('copied_decl_lines')} | {e.get('stub_decl_lines')} | {gb(e.get('bytes', 0))} |"
            f" {e.get('seconds')} s | {t.get('seconds')} s | {gb(k.get('peak_rss_bytes', 0))} | {gb(b.get('peak_rss_bytes', 0))} | {len(r['tries'])} |"
        )
    print(f"\n{tot['ok']} of {len(rs)} chunks accepted; {gb(tot['bytes'])} of chunks in all; splitting {tot['split'] / 60:.1f} min, checking {tot['secs'] / 60:.1f} min; highest kernel memory {gb(tot['rss'])}")


def whole(args):
    secs, cpu, rss = gnu_time(args.time)
    print(f"**{args.label}**: {secs / 60:.1f} min wall, {cpu / 60:.1f} CPU-min, peak memory {gb(rss)}")


def record(args):
    cfg = json.load(open(args.cfg))
    rep = json.load(open(os.path.join(args.work, "report.json")))
    cmp_ = json.load(open(args.compare)) if args.compare and os.path.exists(args.compare) else None
    rs = rows(args.work)
    src = cfg["source"]
    os.makedirs(args.out, exist_ok=True)
    proved = {t["name"]: t for t in rep["targets"]}
    matched = {t["name"]: t for t in (cmp_ or {}).get("targets", [])}
    # One line per headline theorem, with the keys of a data/intake manifest line, plus what this lane can add.
    with open(os.path.join(args.out, "manifest.jsonl"), "w") as f:
        for name, statement in src["theorems"].items():
            t = proved.get(name, {})
            f.write(
                json.dumps(
                    {
                        "name": name,
                        "statement": statement,
                        "module": src["module"],
                        "source_path": src["source_path"],
                        "library": src["library"],
                        "source_url": src["source_url"],
                        "toolchain": src["toolchain"],
                        "via": "export-check",
                        "statement_fingerprint": t.get("statement_fingerprint"),
                        "proved": t.get("kind") == "thm",
                        "statement_matches_challenge": matched.get(name, {}).get("proved_with_challenge_statement"),
                    },
                    ensure_ascii=False,
                )
                + "\n"
            )
    tries = [r["tries"][-1] for r in rs]
    check = {
        "library": src["library"],
        "export": {"url": cfg["export"]["url"], "sha256": cfg["export"]["unpacked_sha256"], "bytes": cfg["export"].get("unpacked_bytes")},
        "challenge": {"url": cfg["challenge"]["url"], "sha256": cfg["challenge"]["unpacked_sha256"]},
        # which kernel checked: the digests of the binaries the receipts name. The commit below is only what was
        # configured when this record was written; receipts gathered from earlier runs may come from another commit.
        "nanoda": {"repo": "https://github.com/ammkrn/nanoda_lib", "commit_configured_at_join": cfg["nanoda_commit"],
                   "kernel_binaries_in_receipts": sorted({(t.get("receipt", {}).get("kernel") or {}).get("binary_blake3", "?") for t in tries}),
                   "declarations_checked": rep["kernel"]["declarations_checked_in_all_chunks"], "axioms_admitted": rep["permitted_axioms"]},
        "split": {
            "chunks": rep["chunks"],
            "chunks_digest": rep["chunks_digest"],
            "target_nodes": cfg["target_nodes"],
            "chunk_bytes_total": rep["chunk_bytes_total"],
            "largest_chunk_bytes": max((t.get("emit", {}).get("bytes", 0) for t in tries), default=0),
            "chunks_needing_proofs_carried_along": sum(1 for r in rs if len(r["tries"]) > 1),
            "kernel_peak_rss_bytes": rep["kernel"]["peak_rss_bytes_max"],
            "bookkeeper_peak_rss_bytes": max((t.get("receipt", {}).get("bookkeeper", {}).get("peak_rss_bytes", 0) for t in tries), default=0),
            "splitter_peak_rss_bytes": max((t.get("emit", {}).get("peak_rss_bytes", 0) for t in tries), default=0),
            "check_seconds_summed": rep["kernel"]["seconds_summed"],
        },
        "table": {"names": rep["names"], "kinds": rep["classes"], "axioms": rep["axioms"], "assumed_statements_matched": rep["assumed_statements_matched"]},
        "statements": cmp_,
        "verdict": rep["verdict"],
        "passed": rep["verdict"] == "accepted" and (cmp_ or {}).get("verdict") == "accepted",
        "run": {"repository": os.environ.get("GITHUB_REPOSITORY"), "run_id": os.environ.get("GITHUB_RUN_ID"), "commit": os.environ.get("GITHUB_SHA")},
    }
    json.dump(check, open(os.path.join(args.out, "check.json"), "w"), indent=1)
    s = check["split"]
    print(f"### {src['library']}: {'PASSED' if check['passed'] else 'NOT PASSED'}\n")
    print(f"- export `{cfg['export']['unpacked_sha256'][:16]}…` checked in **{s['chunks']} chunks**; highest kernel memory **{gb(s['kernel_peak_rss_bytes'])}**, bookkeeper {gb(s['bookkeeper_peak_rss_bytes'])}, splitter {gb(s['splitter_peak_rss_bytes'])}")
    print(f"- {rep['names']} names in the joined table; axioms in it: {', '.join(rep['axioms'])}")
    print(f"- chunks add up to {gb(s['chunk_bytes_total'])}; kernel time summed over chunks {s['check_seconds_summed'] / 3600:.2f} h; {s['chunks_needing_proofs_carried_along']} chunk(s) needed proofs carried along")
    if cmp_:
        print(f"- statements against the challenge: **{cmp_['verdict']}** ({cmp_['identical_definitions']} identical definitions, {cmp_['identical_statements']} identical statements, {cmp_['problem_count']} problems)")
    print("\n| theorem | proved | statement fingerprint | same statement as the challenge |\n|---|---|---|---|")
    for name in src["theorems"]:
        t = proved.get(name, {})
        print(f"| `{name}` | {t.get('kind') == 'thm'} | `{(t.get('statement_fingerprint') or '')[:16]}…` | {matched.get(name, {}).get('proved_with_challenge_statement')} |")
    sys.exit(0 if check["passed"] else 1)


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("shard")
    s.add_argument("--work", required=True)
    s.add_argument("--time")
    s.add_argument("--label", default="ingest")
    w = sub.add_parser("whole")
    w.add_argument("--time", required=True)
    w.add_argument("--label", required=True)
    r = sub.add_parser("record")
    r.add_argument("--work", required=True)
    r.add_argument("--cfg", required=True)
    r.add_argument("--compare")
    r.add_argument("--out", required=True)
    args = ap.parse_args()
    {"shard": shard, "whole": whole, "record": record}[args.cmd](args)


if __name__ == "__main__":
    main()
