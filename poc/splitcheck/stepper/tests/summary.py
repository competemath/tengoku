#!/usr/bin/env python3
"""summary.py <dir-with-case-subdirs>: one table row per result.json made by measure.py."""
import glob, json, os, re, sys

def ms(r, key):
    m = re.search(r'"%s": ([0-9.]+)' % key, r["out"])
    return float(m.group(1)) if m else None

rows = []
for p in sorted(glob.glob(os.path.join(sys.argv[1], "*", "result.json"))):
    R = json.load(open(p))
    st, pc = R.get("stepper", {}), R.get("pieces", {})
    row = {
        "case": R["case"], "size": R["size"],
        "steps": st.get("steps"),
        "orig_ms": ms(R["orig_check"], "total_ms") if "orig_check" in R else None,
        "orig_mb": round(R["orig_check"]["rss_mb"] - R["orig_check_baseline"]["rss_mb"], 1) if "orig_check" in R else None,
        "all_ms": ms(R["step_check_all"], "total_ms"),
        "all_mb": round(R["step_check_all"]["rss_mb"] - R["step_check_baseline"]["rss_mb"], 1),
        "max_ms": ms(R["step_check_all"], "max_ms"),
        "one_ms": ms(R["step_check_largest"], "total_ms") if "step_check_largest" in R else None,
        "one_mb": round(R["step_check_largest"]["rss_mb"] - R["step_check_baseline"]["rss_mb"], 1) if "step_check_largest" in R else None,
        "thms": pc.get("theorems"), "vals": pc.get("values"), "max_nodes": pc.get("max_nodes"),
        "olean_mb": round(R.get("step_olean_bytes", 0) / 1e6, 2),
        "total_nodes": pc.get("total_nodes"),
        "stepper_ms": round(st.get("stepper_ms", 0) - st.get("kernel_ms_in_stepper", 0)),
        "inproc_kernel_ms": round(st.get("kernel_ms_in_stepper", 0)),
        "stepper_mb": round(R["step_compile_kernel_off"]["rss_mb"] - R["step_compile_baseline"]["rss_mb"], 1),
        "compile_on_s": R["step_compile_kernel_on"]["s"],
        "compile_on_mb": round(R["step_compile_kernel_on"]["rss_mb"] - R["step_compile_baseline"]["rss_mb"], 1),
        "max_stack": st.get("max_stack"),
        "same_stmt": R.get("same_statement"),
        "axioms": R["step_compile_kernel_on"]["out"][-60:],
    }
    rows.append(row)
rows.sort(key=lambda r: (r["case"], r["size"]))
cols = ["case", "size", "steps", "orig_ms", "orig_mb", "all_ms", "all_mb", "max_ms", "one_ms", "one_mb", "thms", "vals", "max_nodes", "total_nodes",
        "olean_mb", "stepper_ms", "stepper_mb", "inproc_kernel_ms", "compile_on_s", "compile_on_mb", "max_stack", "same_stmt"]
print(" | ".join(cols))
for r in rows:
    print(" | ".join(str(r[c]) for c in cols))
for r in rows:
    print(r["case"], r["size"], "->", r["axioms"])
