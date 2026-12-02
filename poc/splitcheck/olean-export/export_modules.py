#!/usr/bin/env python3
"""Export a compiled library one module at a time, each from its own files, loading nothing else.

    export_modules.py --lib DIR [--lib DIR ...] --root Init [--root Std ...] --exporter BIN --out DIR [--jobs 4]

Each DIR holds compiled files (Foo/Bar.olean, and Foo/Bar.olean.server / .olean.private for module-system
files). Writes OUT/<Module>.ndjson for the roots and everything they import, and OUT/modules.list with the
files in import order, ready for `splitter ingest-modules`. The exporter is lean4export after
patch_lean4export.py; `--jobs` of them run side by side, each working through its share of the modules one
at a time.
"""
import argparse
import json
import os
import subprocess
import sys
import time


def run_all(cmds):
    """Run commands side by side. Returns [(stdout, seconds, peak RSS in bytes)], in order."""
    start = time.time()
    procs = [subprocess.Popen(c, stdout=subprocess.PIPE, stderr=subprocess.PIPE) for c in cmds]
    outs = []
    for p, c in zip(procs, cmds):
        out, err = p.stdout.read(), p.stderr.read()
        _, status, ru = os.wait4(p.pid, 0)
        if os.waitstatus_to_exitcode(status):
            sys.exit(f"export_modules: {' '.join(c[:3])} failed: {err.decode(errors='replace').strip()[-400:]}")
        outs.append((out, time.time() - start, ru.ru_maxrss if sys.platform == "darwin" else ru.ru_maxrss * 1024))
    return outs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", action="append", required=True, help="a directory of compiled files; repeat for several")
    ap.add_argument("--root", action="append", required=True)
    ap.add_argument("--exporter", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    os.makedirs(args.out, exist_ok=True)

    # every compiled module on disk (the first directory that has a module wins, as on a search path)
    files = {}
    for lib in args.lib:
        for dirpath, _, names in os.walk(lib):
            for n in names:
                if n.endswith(".olean"):
                    module = os.path.relpath(os.path.join(dirpath, n[: -len(".olean")]), lib).replace(os.sep, ".")
                    files.setdefault(module, os.path.join(dirpath, n))
    missing = [r for r in args.root if r not in files]
    if missing:
        sys.exit(f"export_modules: no compiled file for {missing}")

    def lists(items, tag):
        """Write one list file per job; returns the paths."""
        paths = []
        for j in range(args.jobs):
            path = os.path.join(args.out, f".{tag}-{j}.list")
            with open(path, "w") as f:
                f.write("".join(x + "\n" for x in items[j :: args.jobs]))
            paths.append(path)
        return paths

    # what each one imports
    start = time.time()
    modules = sorted(files)
    imports = {}
    outs = run_all([[args.exporter, "--imports", p] for p in lists([files[m] for m in modules], "imports")])
    for j, (out, _, _) in enumerate(outs):
        for module, line in zip(modules[j :: args.jobs], out.decode().splitlines()):
            imports[module] = json.loads(line)
    t_imports = time.time() - start

    # the roots and everything they import, each after what it imports
    order, state = [], {}
    for root in args.root:
        if state.get(root):
            continue
        state[root] = 1
        stack = [(root, iter(imports[root]))]
        while stack:
            module, it = stack[-1]
            nxt = next((d for d in it if not state.get(d)), None)
            if nxt is None:
                order.append(module)
                stack.pop()
            elif nxt not in imports:
                sys.exit(f"export_modules: {module} imports {nxt}, which has no compiled file")
            else:
                state[nxt] = 1
                stack.append((nxt, iter(imports[nxt])))

    def row(module):
        base = files[module]
        parts = [base] + [p for p in (base + ".server", base + ".private") if os.path.exists(p)]
        if len(parts) == 2:
            sys.exit(f"export_modules: {module} has only one of .olean.server / .olean.private")
        return "\t".join([os.path.join(args.out, module + ".ndjson")] + parts), sum(os.path.getsize(p) for p in parts)

    rows = [row(m) for m in order]
    start = time.time()
    outs = run_all([[args.exporter, "--batch", p] for p in lists([r[0] for r in rows], "export")])
    wall = time.time() - start
    dests = [os.path.join(args.out, m + ".ndjson") for m in order]
    sizes = [os.path.getsize(d) for d in dests]
    with open(os.path.join(args.out, "modules.list"), "w") as f:
        f.write("".join(d + "\n" for d in dests))
    big = max(range(len(order)), key=lambda i: sizes[i])
    stats = {
        "compiled_modules_on_disk": len(files),
        "modules": len(order),
        "export_bytes": sum(sizes),
        "compiled_bytes": sum(r[1] for r in rows),
        "largest_export": {"module": order[big], "bytes": sizes[big]},
        "peak_rss_bytes_of_any_exporter": max(o[2] for o in outs),
        "seconds": {"reading_imports": round(t_imports, 1), "exporting": round(wall, 1)},
        "jobs": args.jobs,
    }
    json.dump(stats, open(os.path.join(args.out, "modules.stats.json"), "w"), indent=1)
    print(json.dumps(stats))


if __name__ == "__main__":
    main()
