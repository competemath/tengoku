#!/usr/bin/env python3
"""Turn the results of a stress run into one board: for each shape, how far it gets and what it costs.

    board.py <dir with */result.json> <grid.json> [--out board.json]

For each shape the board gives every size tried with pass or the stage it stopped at, and "reach": the largest
size that passed with every smaller tried size passing too. Markdown goes to stdout.
"""
import glob
import json
import os
import sys


def main():
    src, grid_path = sys.argv[1], sys.argv[2]
    out_path = sys.argv[sys.argv.index("--out") + 1] if "--out" in sys.argv else None
    grid = json.load(open(grid_path))["stress"]["grid"]
    results = {}
    for path in glob.glob(os.path.join(src, "**", "result.json"), recursive=True):
        r = json.load(open(path))
        if r.get("variant"):
            # a case run with its own switches (`shape:size:FRUGAL_X=v`), for comparison: listed, never counted
            print(f"variant, not counted: {r['shape']} {r['size']} {r['variant']}: {'pass' if r.get('pass') else 'stopped at ' + str(r.get('stopped_at'))}")
            continue
        results[(r["shape"], r["size"])] = r
    board = {}
    print("| shape | " + " | ".join(f"level {i}" for i in range(max(len(v) for v in grid.values()))) + " | reach |")
    print("|---|" + "---|" * (max(len(v) for v in grid.values()) + 1))
    for shape, sizes in grid.items():
        cells, reach, broken = [], None, False
        for size in sizes:
            r = results.get((shape, size))
            if r is None:
                cells.append(f"{size}: not run")
                continue
            check = r["stages"].get("check", {}).get("detail", {})
            cost = f"{r.get('total_seconds', 0) / 60:.1f} min, {check.get('kernel_peak_rss_bytes', 0) / 1e9:.1f} GB"
            if r["pass"]:
                fb = r.get("fell_back")
                cells.append(f"{size}: **pass** ({cost})" + (f" on fallback {fb['by']}" if fb else ""))
                if not broken:
                    reach = size
            else:
                broken = True
                cells.append(f"{size}: stopped at **{r['stopped_at']}** ({cost})")
        cells += [""] * (max(len(v) for v in grid.values()) - len(cells))
        board[shape] = {"reach": reach, "sizes": {str(s): (results[(shape, s)]["pass"] if (shape, s) in results else None) for s in sizes}}
        print(f"| {shape} | " + " | ".join(cells) + f" | {reach if reach is not None else 'none'} |")
    tried = [r for r in results.values()]
    print(f"\n{sum(1 for r in tried if r['pass'])} of {len(tried)} cases passed; {sum(1 for b in board.values() if b['reach'] is not None)} of {len(board)} shapes have a passing size")
    if out_path:
        json.dump({"board": board, "cases": {f"{k[0]}:{k[1]}": {"pass": v["pass"], "stopped_at": v["stopped_at"], "total_seconds": v.get("total_seconds"), "fell_back": (v.get("fell_back") or {}).get("by"), "stages": {s: {x: y for x, y in d.items() if x != "tail"} for s, d in v["stages"].items()}} for k, v in sorted(results.items())}}, open(out_path, "w"), indent=1)


if __name__ == "__main__":
    main()
