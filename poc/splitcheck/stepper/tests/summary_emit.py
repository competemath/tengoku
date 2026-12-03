#!/usr/bin/env python3
"""Table from the result files of measure_emit.py:  summary_emit.py results/emit_*.json"""
import json, sys

rows = []
for p in sys.argv[1:]:
    R = json.load(open(p))
    st, P = R.get("stepper", {}), list(R.get("parts", {}).values())
    g, gb, pb = R.get("gen", {}), R.get("gen_baseline", {}), R.get("part_baseline", {})
    rep = R.get("replay", {})
    row = {
        "case": R["case"], "size": R["size"], "steps": st.get("steps"),
        "gen_s": g.get("s"), "gen_foot_mb": g.get("foot_mb"), "gen_base_foot_mb": gb.get("foot_mb"),
        "gen_rss_mb": g.get("rss_mb"), "gen_base_rss_mb": gb.get("rss_mb"),
        "max_stack": st.get("max_stack"), "stack_blocks": st.get("stack_blocks_written"),
        "val_reads": st.get("value_reads"), "stmt_reads": st.get("statement_reads"), "check_retries": st.get("check_retries"),
        "thms": st.get("theorems"), "vals": st.get("values"), "max_nodes": st.get("max_piece_nodes"),
        "parts": R.get("n_parts"), "src_mb": round(R.get("parts_source_bytes", 0) / 1e6, 1),
        "olean_mb": round(sum(p["olean_bytes"] for p in P) / 1e6, 1) if P else None,
        "parts_done": len(P),
        "parts_total_s": round(sum(p["s"] for p in P), 1) if P else None,
        "part_max_s": max(p["s"] for p in P) if P else None,
        "part_max_foot_mb": max(p["foot_mb"] for p in P) if P else None,
        "part_base_foot_mb": pb.get("foot_mb"),
        "part_first_rss_mb": R["parts"]["0"]["rss_mb"] if P else None,
        "part_max_rss_mb": max(p["rss_mb"] for p in P) if P else None,
        "part_base_rss_mb": pb.get("rss_mb"),
        "main_s": R.get("main_compile", {}).get("s"), "main_foot_mb": R.get("main_compile", {}).get("foot_mb"),
        "axioms": R.get("main_compile", {}).get("out"), "same_stmt": R.get("same_statement"),
        "replay_ms": "/".join(str(round(e["all"].get("total_ms", 0))) for e in rep.values()),
        "largest_alone_ms": max((e.get("largest_alone_ms") or 0) for e in rep.values()) if rep else None,
        "leanchecker_ok": all(e["leanchecker"]["exit"] == 0 for e in rep.values()) and R.get("leanchecker_main", {}).get("exit") == 0 if rep else None,
    }
    rows.append(row)
rows.sort(key=lambda r: (r["case"], r["size"]))
cols = list(rows[0].keys()) if rows else []
print(" | ".join(cols))
for r in rows:
    print(" | ".join(str(r[c]) for c in cols))
