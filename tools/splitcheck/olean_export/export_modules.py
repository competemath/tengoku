#!/usr/bin/env python3
"""Export a compiled library one module at a time, ready for `splitter ingest-modules`.

export_modules.py --lib DIR [--lib DIR ...] --root Init [--root Std ...] --exporter BIN --out DIR [--jobs 4]
"""

from __future__ import annotations

import argparse
import contextlib
import json
import os
import subprocess
import sys
import tempfile
import time
import unicodedata

ALLOWED_EXPORTER_NAMES = {
    "lean4export": "lean4export",
    "olean-export": "olean-export",
    "fake-exporter": "fake-exporter",
}


def _checked_dir(path: str, *, allow_home: bool = False) -> str:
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
        sys.exit(f"export_modules: path outside allowed workspace/temp roots: {real}")
    return real


def is_plain_component(comp: str) -> bool:
    if not comp:
        return False
    c0 = comp[0]
    if not (c0 == "_" or unicodedata.category(c0).startswith("L")):
        return False
    for ch in comp[1:]:
        cat = unicodedata.category(ch)
        if not (cat.startswith(("L", "N")) or ch in "_'!?"):
            return False
    return True


def escaped_module_of_parts(parts: list[str] | tuple[str, ...]) -> str:
    return ".".join(p if is_plain_component(p) else f"«{p}»" for p in parts)


def _validate_executable(path: str) -> str:
    real = os.path.realpath(path)
    parent = _checked_dir(os.path.dirname(real), allow_home=True)
    base = ALLOWED_EXPORTER_NAMES.get(os.path.basename(real))
    if base is None:
        sys.exit(f"export_modules: exporter basename must be lean4export/olean-export: {real}")
    checked = os.path.join(parent, base)
    if not os.path.isfile(checked) or not os.access(checked, os.X_OK):
        sys.exit(f"export_modules: exporter binary is not executable: {checked}")
    return checked


def _run_shards(exe: str, flag: str, list_paths: list[str], out_real: str) -> list[tuple[bytes, float, int]]:
    if flag not in ("--imports", "--batch"):
        raise ValueError(f"unsupported exporter flag: {flag}")
    checked_exe = _validate_executable(exe)
    safe_lists: list[str] = []
    for lp in list_paths:
        lp_real = os.path.realpath(lp)
        if not lp_real.startswith(out_real + os.sep):
            sys.exit(f"export_modules: shard list outside output directory: {lp_real}")
        safe_lists.append(lp_real)
    start = time.time()
    outs: list[tuple[bytes, float, int]] = []
    with contextlib.ExitStack() as stack:
        running = []
        try:
            for lp, lp_real in zip(list_paths, safe_lists):
                out_f = stack.enter_context(tempfile.TemporaryFile())
                err_f = stack.enter_context(tempfile.TemporaryFile())
                proc = subprocess.Popen([checked_exe, flag, lp_real], stdout=out_f, stderr=err_f)
                running.append((proc, lp, out_f, err_f))
            for p, lp, out_f, err_f in running:
                _, status, ru = os.wait4(p.pid, 0)
                p.returncode = os.waitstatus_to_exitcode(status)
                out_f.seek(0)
                out = out_f.read()
                if p.returncode:
                    err_f.seek(0)
                    tail = err_f.read().decode(errors="replace").strip()[-400:]
                    sys.exit(f"export_modules: {flag} {lp} failed: {tail}")
                rss = ru.ru_maxrss if sys.platform == "darwin" else ru.ru_maxrss * 1024
                outs.append((out, time.time() - start, rss))
        finally:
            for p, _, _, _ in running:
                if p.returncode is None:
                    p.kill()
                    p.wait()
    return outs


def _discover_oleans(libs: list[str]) -> dict[str, str]:
    files: dict[str, str] = {}
    for lib in libs:
        lib_real = os.path.realpath(lib)
        if not os.path.isdir(lib_real):
            continue
        for dirpath, _, names in os.walk(lib_real):
            for n in sorted(names):
                if not n.endswith(".olean"):
                    continue
                rel = os.path.relpath(os.path.join(dirpath, n[: -len(".olean")]), lib_real)
                parts = rel.split(os.sep)
                if len(parts) >= 2 and parts[-2] == "_frugal" and parts[-1] == "slice":
                    continue
                files.setdefault(escaped_module_of_parts(parts), os.path.join(dirpath, n))
    return files


def _topo_postorder(roots: list[str], imports: dict[str, list[str]]) -> list[str]:
    order: list[str] = []
    state: dict[str, int] = {}
    for root in roots:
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
    return order


def export_library(libs: list[str], roots: list[str], exporter: str, out_dir: str, jobs: int = 4) -> dict:
    if jobs < 1 or jobs > 64:
        sys.exit(f"export_modules: --jobs must be between 1 and 64, got {jobs}")
    out_real = _checked_dir(out_dir)
    os.makedirs(out_real, exist_ok=True)
    exe = _validate_executable(exporter)
    files = _discover_oleans(libs)
    missing = [r for r in roots if r not in files]
    if missing:
        sys.exit(f"export_modules: no compiled file for {missing}")

    def write_lists(items: list[str], tag: str) -> list[str]:
        paths: list[str] = []
        for j in range(jobs):
            shard = items[j::jobs]
            if not shard:
                continue
            p = os.path.realpath(os.path.join(out_real, f".{tag}-{j}.list"))
            if not p.startswith(out_real + os.sep):
                sys.exit("export_modules: invalid shard list path")
            with open(p, "w", encoding="utf-8") as f:
                f.write("".join(x + "\n" for x in shard))
            paths.append(p)
        return paths

    t0 = time.time()
    modules = sorted(files)
    imports: dict[str, list[str]] = {}
    imp_outs = _run_shards(exe, "--imports", write_lists([files[m] for m in modules], "imports"), out_real)
    for j, (out_bytes, _, _) in enumerate(imp_outs):
        shard_mods = modules[j::jobs]
        lines = out_bytes.decode("utf-8").splitlines()
        if len(lines) != len(shard_mods):
            sys.exit(f"export_modules: expected {len(shard_mods)} import lines on shard {j}, got {len(lines)}")
        for mod, line in zip(shard_mods, lines):
            imports[mod] = json.loads(line)
    t_imports = time.time() - t0

    order = _topo_postorder(roots, imports)
    rows: list[tuple[str, int]] = []
    for mod in order:
        base = files[mod]
        parts = [base] + [p for p in (base + ".server", base + ".private") if os.path.exists(p)]
        if len(parts) == 2:
            sys.exit(f"export_modules: {mod} has only one of .olean.server / .olean.private")
        dest = os.path.realpath(os.path.join(out_real, mod + ".ndjson"))
        if os.path.dirname(dest) != out_real:
            sys.exit(f"export_modules: invalid module name {mod!r}")
        rows.append(("\t".join([dest, *parts]), sum(os.path.getsize(p) for p in parts)))

    t1 = time.time()
    batch_outs = _run_shards(exe, "--batch", write_lists([r[0] for r in rows], "export"), out_real)
    wall = time.time() - t1

    dests = [os.path.join(out_real, m + ".ndjson") for m in order]
    sizes = [os.path.getsize(d) for d in dests]
    mod_list_path = os.path.realpath(os.path.join(out_real, "modules.list"))
    stats_path = os.path.realpath(os.path.join(out_real, "modules.stats.json"))
    if not mod_list_path.startswith(out_real + os.sep) or not stats_path.startswith(out_real + os.sep):
        sys.exit("export_modules: invalid output summary path")
    with open(mod_list_path, "w", encoding="utf-8") as f:
        f.write("".join(d + "\n" for d in dests))
    big = max(range(len(order)), key=lambda i: sizes[i]) if order else 0
    stats = {
        "compiled_modules_on_disk": len(files),
        "modules": len(order),
        "export_bytes": sum(sizes),
        "compiled_bytes": sum(r[1] for r in rows),
        "largest_export": {"module": order[big], "bytes": sizes[big]} if order else None,
        "peak_rss_bytes_of_any_exporter": max((o[2] for o in batch_outs), default=0),
        "seconds": {"reading_imports": round(t_imports, 1), "exporting": round(wall, 1)},
        "jobs": jobs,
    }
    with open(stats_path, "w", encoding="utf-8") as f:
        json.dump(stats, f, indent=1)
    print(json.dumps(stats))
    return stats


def main(argv: list[str] | None = None) -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", action="append", required=True)
    ap.add_argument("--root", action="append", required=True)
    ap.add_argument("--exporter", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--jobs", type=int, default=4)
    ns = vars(ap.parse_args(argv))
    export_library(
        libs=[str(x) for x in ns["lib"]],
        roots=[str(x) for x in ns["root"]],
        exporter=str(ns["exporter"]),
        out_dir=_checked_dir(str(ns["out"])),
        jobs=int(ns["jobs"]),
    )


if __name__ == "__main__":
    main()
