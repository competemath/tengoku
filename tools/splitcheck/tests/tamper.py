#!/usr/bin/env python3
"""Tamper tests: every dishonest split must be refused by the kernel or the bookkeeper.

Modes:
  1. Self-contained (`BOOKKEEPER=... NANODA=... python3 tools/splitcheck/tests/tamper.py --self-test`):
     Builds a 3-chunk Calculus-of-Constructions NDJSON fixture, receipts all 3 chunks through real
     nanoda + bookkeeper, and verifies all 10 tamper cases (including `.uses.bin` digest forgery,
     hidden `sorryAx` across assumed theorem stubs, and `--targets-file` / `--all-theorems` axiom audits).
  2. External split (`SPLITTER=... BOOKKEEPER=... NANODA=... python3 tools/splitcheck/tests/tamper.py --tables T --work W`):
     Runs the tamper suite against an existing `splitter` + `pipeline.py` work directory.
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

PERMITTED = "propext,Classical.choice,Quot.sound,Lean.trustCompiler,Lean.ofReduceBool,Lean.ofReduceNat,sorryAx"
PERMITTED_SET = set(PERMITTED.split(","))


def sh(cmd: list[str]) -> tuple[int, str, str]:
    p = subprocess.run(cmd, capture_output=True, text=True, check=False)
    return p.returncode, p.stdout, p.stderr


class Chunk:
    """A chunk file, parsed just enough to edit declarations for tamper tests."""

    def __init__(self, path: str) -> None:
        with open(path, encoding="utf-8") as f:
            self.lines = f.read().splitlines()
        self.names: dict[int, str] = {0: ""}
        self.decls: list[tuple[int, str, dict]] = []
        self.exprs = 0
        for i, raw in enumerate(self.lines):
            if raw.startswith('{"app"'):
                self.exprs += 1
                continue
            j = json.loads(raw)
            if "in" in j:
                body = j.get("str") or j.get("num")
                assert body is not None
                part = str(body["str"] if "str" in j else body["i"])
                pre = self.names[body["pre"]]
                self.names[j["in"]] = f"{pre}.{part}" if pre else part
            elif "ie" in j:
                self.exprs += 1
            else:
                kind = next((k for k in ("axiom", "def", "thm", "opaque", "quot", "inductive") if k in j), None)
                if kind:
                    self.decls.append((i, kind, j[kind]))

    def write(self, path: str, edits: list[tuple[int, str, dict]] | None = None, extra: list[str] | tuple[str, ...] = ()) -> None:
        out = list(self.lines)
        for i, kind, body in edits or []:
            out[i] = json.dumps({kind: body}, separators=(",", ":"))
        with open(path, "w", encoding="utf-8") as f:
            f.write("\n".join(out + list(extra)) + "\n")


class MiniNdjson:
    """Minimal NDJSON builder for the 3-chunk self-test fixture."""

    def __init__(self) -> None:
        meta = {
            "meta": {
                "exporter": {"name": "lean4export", "version": "3.1.0"},
                "lean": {"version": "4.34.0-rc2", "githash": "0"},
                "format": {"version": "3.1.0"},
            }
        }
        self.lines: list[str] = [json.dumps(meta, separators=(",", ":"))]
        self.names: dict[tuple[str, ...], int] = {(): 0}
        self.expr_map: dict[str, int] = {}

    def name(self, dotted: str) -> int:
        cur: tuple[str, ...] = ()
        for part in dotted.split("."):
            cur = (*cur, part)
            if cur not in self.names:
                pre = self.names[cur[:-1]]
                idx = len(self.names)
                self.lines.append(json.dumps({"in": idx, "str": {"pre": pre, "str": part}}, separators=(",", ":")))
                self.names[cur] = idx
        return self.names[cur]

    def _expr(self, payload: dict) -> int:
        key = json.dumps(payload, sort_keys=True, separators=(",", ":"))
        existing = self.expr_map.get(key)
        if existing is not None:
            return existing
        idx = len(self.expr_map)
        row = dict(payload)
        row["ie"] = idx
        self.lines.append(json.dumps(row, separators=(",", ":")))
        self.expr_map[key] = idx
        return idx

    def add_core_terms(self) -> dict[str, int]:
        prop = self._expr({"sort": 0})
        b0 = self._expr({"bvar": 0})
        b1 = self._expr({"bvar": 1})
        nx = self.name("_x")
        # P1 := forall (A : Prop), A -> A
        a_to_a = self._expr({"forallE": {"name": nx, "type": b0, "body": b1, "binderInfo": "default"}})
        p1 = self._expr({"forallE": {"name": nx, "type": prop, "body": a_to_a, "binderInfo": "default"}})
        lam_id = self._expr({"lam": {"name": nx, "type": b0, "body": b0, "binderInfo": "default"}})
        proof_p1 = self._expr({"lam": {"name": nx, "type": prop, "body": lam_id, "binderInfo": "default"}})
        # P2 := forall (A : Prop) (B : Prop), A -> B -> A
        b2 = self._expr({"bvar": 2})
        b3 = self._expr({"bvar": 3})
        b_to_a = self._expr({"forallE": {"name": nx, "type": b1, "body": b3, "binderInfo": "default"}})
        a_to_b_to_a = self._expr({"forallE": {"name": nx, "type": b1, "body": b_to_a, "binderInfo": "default"}})
        for_b = self._expr({"forallE": {"name": nx, "type": prop, "body": a_to_b_to_a, "binderInfo": "default"}})
        p2 = self._expr({"forallE": {"name": nx, "type": prop, "body": for_b, "binderInfo": "default"}})
        lam_b = self._expr({"lam": {"name": nx, "type": b1, "body": b1, "binderInfo": "default"}})
        lam_a = self._expr({"lam": {"name": nx, "type": b1, "body": lam_b, "binderInfo": "default"}})
        lam_B = self._expr({"lam": {"name": nx, "type": prop, "body": lam_a, "binderInfo": "default"}})
        proof_p2 = self._expr({"lam": {"name": nx, "type": prop, "body": lam_B, "binderInfo": "default"}})
        # BinType := forall (A : Prop), A -> A -> A, with two distinct well-typed bodies (bvar 1 vs bvar 0)
        aa_to_a = self._expr({"forallE": {"name": nx, "type": b1, "body": b2, "binderInfo": "default"}})
        a_aa_to_a = self._expr({"forallE": {"name": nx, "type": b0, "body": aa_to_a, "binderInfo": "default"}})
        bin_ty = self._expr({"forallE": {"name": nx, "type": prop, "body": a_aa_to_a, "binderInfo": "default"}})
        pick1_in2 = self._expr({"lam": {"name": nx, "type": b1, "body": b1, "binderInfo": "default"}})
        pick1_in1 = self._expr({"lam": {"name": nx, "type": b0, "body": pick1_in2, "binderInfo": "default"}})
        val_pick1 = self._expr({"lam": {"name": nx, "type": prop, "body": pick1_in1, "binderInfo": "default"}})
        pick2_in2 = self._expr({"lam": {"name": nx, "type": b1, "body": b0, "binderInfo": "default"}})
        pick2_in1 = self._expr({"lam": {"name": nx, "type": b0, "body": pick2_in2, "binderInfo": "default"}})
        val_pick2 = self._expr({"lam": {"name": nx, "type": prop, "body": pick2_in1, "binderInfo": "default"}})
        _ = b3
        return {
            "p1": p1,
            "proof_p1": proof_p1,
            "p2": p2,
            "proof_p2": proof_p2,
            "bin_ty": bin_ty,
            "val_pick1": val_pick1,
            "val_pick2": val_pick2,
        }

    def const(self, dotted: str) -> int:
        return self._expr({"const": {"name": self.name(dotted), "us": []}})

    def axiom(self, dotted: str, ty: int) -> None:
        self.lines.append(
            json.dumps({"axiom": {"name": self.name(dotted), "levelParams": [], "type": ty, "isUnsafe": False}}, separators=(",", ":"))
        )

    def defn(self, dotted: str, ty: int, val: int) -> None:
        ni = self.name(dotted)
        payload = {"def": {"name": ni, "levelParams": [], "type": ty, "value": val, "hints": "abbrev", "safety": "safe", "all": [ni]}}
        self.lines.append(json.dumps(payload, separators=(",", ":")))

    def thm(self, dotted: str, ty: int, val: int) -> None:
        ni = self.name(dotted)
        self.lines.append(
            json.dumps({"thm": {"name": ni, "levelParams": [], "type": ty, "value": val, "all": [ni]}}, separators=(",", ":"))
        )

    def save(self, path: Path) -> None:
        path.write_text("\n".join(self.lines) + "\n", encoding="utf-8")


def build_selftest_fixture(work: Path, bookkeeper: str, nanoda: str) -> tuple[Path, Path, int]:
    """Create a 3-chunk NDJSON fixture and receipt all 3 chunks with real nanoda + bookkeeper."""
    rdir = work / "receipts"
    tdir = work / "tamper"
    rdir.mkdir(parents=True, exist_ok=True)
    tdir.mkdir(parents=True, exist_ok=True)

    # Chunk 0: base axioms (including sorryAx and Lean.trustCompiler), 2 defs, clean + tainted theorems.
    m0 = MiniNdjson()
    t0 = m0.add_core_terms()
    m0.axiom("propext", t0["p1"])
    m0.axiom("sorryAx", t0["p2"])
    m0.axiom("Lean.trustCompiler", t0["p1"])
    m0.defn("Lib.pick_first", t0["bin_ty"], t0["val_pick1"])
    m0.defn("Lib.pick_second", t0["bin_ty"], t0["val_pick2"])
    m0.thm("Lib.unused_early", t0["p1"], t0["proof_p1"])
    m0.thm("Lib.clean_early", t0["p1"], t0["proof_p1"])
    c_sorry = m0.const("sorryAx")
    c_comp = m0.const("Lean.trustCompiler")
    m0.thm("Lib.tainted_sorry", t0["p2"], c_sorry)
    m0.thm("Lib.tainted_compiler", t0["p1"], c_comp)
    c0_path = work / "c00000.ndjson"
    m0.save(c0_path)

    # Chunk 1: intermediate chunk assuming Lib.clean_early and proving Lib.mid_clean.
    m1 = MiniNdjson()
    t1 = m1.add_core_terms()
    m1.defn("Lib.pick_first", t1["bin_ty"], t1["val_pick1"])
    m1.defn("Lib.pick_second", t1["bin_ty"], t1["val_pick2"])
    m1.axiom("Lib.clean_early", t1["p1"])
    c_clean1 = m1.const("Lib.clean_early")
    m1.thm("Lib.mid_clean", t1["p1"], c_clean1)
    c1_path = work / "c00001.ndjson"
    m1.save(c1_path)

    # Chunk 2: target chunk assuming stubs (never mentioning sorryAx or Lean.trustCompiler directly!).
    m2 = MiniNdjson()
    t2 = m2.add_core_terms()
    m2.defn("Lib.pick_first", t2["bin_ty"], t2["val_pick1"])
    m2.defn("Lib.pick_second", t2["bin_ty"], t2["val_pick2"])
    m2.axiom("Lib.mid_clean", t2["p1"])
    m2.axiom("Lib.tainted_sorry", t2["p2"])
    m2.axiom("Lib.tainted_compiler", t2["p1"])
    c_mid = m2.const("Lib.mid_clean")
    c_ts = m2.const("Lib.tainted_sorry")
    c_tc = m2.const("Lib.tainted_compiler")
    m2.thm("Lib.goal_p1", t2["p1"], c_mid)
    m2.thm("Lib.goal_p2", t2["p2"], t2["proof_p2"])
    m2.thm("Lib.goal_hidden_sorry", t2["p2"], c_ts)
    m2.thm("Lib.goal_compiler", t2["p1"], c_tc)
    c2_path = work / "c00002.ndjson"
    m2.save(c2_path)

    for idx, cp in enumerate((c0_path, c1_path, c2_path)):
        prefix = str(rdir / f"c{idx:05d}")
        rc, _, err = sh([bookkeeper, "receipt", str(cp), "--out", prefix, "--nanoda", nanoda, "--threads", "2"])
        if rc != 0:
            raise SystemExit(f"tamper self-test: chunk {idx} receipt failed (exit {rc}): {err}")

    shutil.copyfile(c0_path, tdir / "first.ndjson")
    shutil.copyfile(c2_path, tdir / "base.ndjson")
    plan = {"chunks": [{"chunk": 0, "lo": 0, "hi": 9}, {"chunk": 1, "lo": 9, "hi": 10}, {"chunk": 2, "lo": 10, "hi": 14}]}
    (work / "plan.json").write_text(json.dumps(plan), encoding="utf-8")
    # In chunk 2, first 5 declarations are external (2 copied defs + 3 assumed stubs).
    return c2_path, c0_path, 5


def prepare_chunks(args: argparse.Namespace, bookkeeper: str, nanoda: str) -> tuple[list[str], int, str, str, int, Path]:
    if args.self_test or not args.work:
        work = Path(args.work) if args.work else Path(tempfile.mkdtemp(prefix="splitcheck-tamper-"))
        base_p, first_p, n_ext = build_selftest_fixture(work, bookkeeper, nanoda)
        good = [str(work / "receipts" / f"c{i:05d}") for i in range(3)]
        return good, 2, str(base_p), str(first_p), n_ext, work / "tamper"

    splitter = os.environ["SPLITTER"]
    work = Path(args.work)
    with open(work / "plan.json", encoding="utf-8") as f:
        plan = json.load(f)["chunks"]
    if len(plan) < 3:
        raise SystemExit("tamper: need a plan with at least 3 chunks")
    ci = args.chunk if args.chunk is not None else min(3, len(plan) - 1)
    good = [str(work / "receipts" / f"c{c['chunk']:05d}") for c in plan]
    tdir = work / "tamper"
    tdir.mkdir(parents=True, exist_ok=True)
    base = str(tdir / "base.ndjson")
    code, out, err = sh([splitter, "emit", args.tables, "--lo", str(plan[ci]["lo"]), "--hi", str(plan[ci]["hi"]), "--out", base])
    if code:
        raise SystemExit(f"tamper: emit failed: {err}")
    emit = json.loads(out)
    n_ext = emit["copied_decl_lines"] + emit["stub_decl_lines"]
    first = str(tdir / "first.ndjson")
    code0, _, err0 = sh([splitter, "emit", args.tables, "--lo", str(plan[0]["lo"]), "--hi", str(plan[0]["hi"]), "--out", first])
    if code0:
        raise SystemExit(f"tamper: first chunk emit failed: {err0}")
    return good, ci, base, first, n_ext, tdir


def run_extra_phase4_cases(bookkeeper: str, nanoda: str, good: list[str], ci: int, tdir: Path, record_fn) -> None:
    """Run Phase 4A tamper cases: `.uses.bin` forgery & stripped `uses` on `good[ci]`, plus synthetic hidden-axiom checks."""
    out_bin = str(tdir / "t_p4.bin")
    rep_json = str(tdir / "r_p4.json")

    def with_chunk(prefix: str) -> list[str]:
        return [*good[:ci], prefix, *good[ci + 1 :]]

    # Case 7a: forged/corrupted `<prefix>.uses.bin` digest mismatch on the active split's chunk `ci`.
    forged_prefix = str(tdir / "c_forged_uses")
    for ext in (".json", ".bin", ".uses.bin"):
        shutil.copyfile(good[ci] + ext, forged_prefix + ext)
    uses_bytes = bytearray(Path(forged_prefix + ".uses.bin").read_bytes())
    uses_bytes[0] ^= 0xFF
    Path(forged_prefix + ".uses.bin").write_bytes(bytes(uses_bytes))
    rc7, out7, _ = sh([bookkeeper, "join", "--permitted", PERMITTED, "--out", out_bin, "--report", rep_json, *with_chunk(forged_prefix)])
    reason7 = json.loads(out7).get("reason", "") if out7.strip().startswith("{") else ""
    record_fn(
        "forged .uses.bin digest mismatch",
        rc7 != 0 and "uses file is not the one this receipt was written with" in reason7,
        f"join exit {rc7}: {reason7}",
    )

    # Case 7b: stripped `uses` object in receipt header (must fail closed even without `--require-target-axioms`).
    stripped_prefix = str(tdir / "c_stripped_uses")
    for ext in (".json", ".bin", ".uses.bin"):
        shutil.copyfile(good[ci] + ext, stripped_prefix + ext)
    hdr_p = Path(stripped_prefix + ".json")
    hdr = json.loads(hdr_p.read_text(encoding="utf-8"))
    hdr.pop("uses", None)
    hdr_p.write_text(json.dumps(hdr), encoding="utf-8")
    rc7b, out7b, _ = sh(
        [bookkeeper, "join", "--permitted", PERMITTED, "--out", out_bin, "--report", rep_json, *with_chunk(stripped_prefix)]
    )
    reason7b = json.loads(out7b).get("reason", "") if out7b.strip().startswith("{") else ""
    record_fn(
        "stripped uses metadata in receipt header",
        rc7b != 0 and "receipt has no uses digest" in reason7b,
        f"join exit {rc7b}: {reason7b}",
    )

    # Synthetic 3-chunk fixture cases (cleaned up automatically so external `--work` is never polluted).
    with tempfile.TemporaryDirectory(prefix="splitcheck-phase4a-") as tmp_sub:
        sub = Path(tmp_sub)
        build_selftest_fixture(sub, bookkeeper, nanoda)
        prefixes = [str(sub / "receipts" / f"c{i:05d}") for i in range(3)]
        sub_bin = str(sub / "table.bin")
        sub_rep = str(sub / "report.json")

        # Case 8 (fixture): hidden `sorryAx` reachable through an assumed theorem stub in chunk 0.
        rc8a, out8a, _ = sh(
            [
                bookkeeper,
                "join",
                "--permitted",
                PERMITTED,
                "--targets",
                "Lib.goal_hidden_sorry",
                "--out",
                sub_bin,
                "--report",
                sub_rep,
                *prefixes,
            ]
        )
        rep8a = json.loads(out8a)
        rc8b, out8b, _ = sh(
            [bookkeeper, "join", "--permitted", PERMITTED, "--all-theorems", "--out", sub_bin, "--report", sub_rep, *prefixes]
        )
        rep8b = json.loads(out8b)
        ok8 = (
            rc8a != 0
            and rc8b != 0
            and rep8a.get("verdict") == "rejected"
            and len(rep8a.get("refused_targets", [])) >= 1
            and rep8b.get("all_theorems", {}).get("refused_count", 0) >= 2
        )
        record_fn(
            "hidden sorryAx reachable via assumed theorem stub (fixture)",
            ok8,
            f"target exit {rc8a} ({rep8a.get('reason')}); --all-theorems exit {rc8b}",
        )

        # Case 9 (fixture): non-standard axiom (`Lean.trustCompiler`) caught via `--targets-file`.
        tf_path = sub / "targets.txt"
        tf_path.write_text("# theorem targets\nLib.goal_p1\nLib.goal_compiler\n", encoding="utf-8")
        strict_refuse = "sorryAx,Lean.trustCompiler,Lean.ofReduceBool,Lean.ofReduceNat"
        rc9a, out9a, _ = sh(
            [
                bookkeeper,
                "join",
                "--permitted",
                PERMITTED,
                "--targets-file",
                str(tf_path),
                "--refuse-for-targets",
                strict_refuse,
                "--out",
                sub_bin,
                "--report",
                sub_rep,
                *prefixes,
            ]
        )
        rep9a = json.loads(out9a)
        ok9 = rc9a != 0 and any("Lean.trustCompiler" in (r.get("axioms") or []) for r in rep9a.get("refused_targets", []))
        record_fn(
            "non-standard axiom caught via --targets-file (fixture)",
            ok9,
            f"join exit {rc9a}: {rep9a.get('reason')}",
        )


def run_classic_cases(
    bookkeeper: str, nanoda: str, good: list[str], ci: int, base: str, first_path: str, n_ext: int, tdir: Path, record_fn
) -> bool:
    ch = Chunk(base)
    first = Chunk(first_path)
    ext, own = ch.decls[:n_ext], ch.decls[n_ext:]
    stubs = [d for d in ext if d[1] == "axiom" and ch.names[d[2]["name"]] not in PERMITTED_SET]

    def receipt(path: str, tag: str, kernel: bool = True) -> tuple[int, str, str]:
        prefix = str(tdir / tag)
        cmd = [bookkeeper, "receipt", path, "--out", prefix] + (["--nanoda", nanoda, "--threads", "2"] if kernel else [])
        code, _, err = sh(cmd)
        return code, prefix, err

    def join(prefixes: list[str]) -> tuple[int, str]:
        cmd = [bookkeeper, "join", "--permitted", PERMITTED, "--out", str(tdir / "t.bin"), "--report", str(tdir / "r.json"), *prefixes]
        code, out, err = sh(cmd)
        try:
            return code, json.loads(out).get("reason") or ""
        except ValueError:
            return code, err.strip()

    def with_chunk(prefix: str) -> list[str]:
        return [*good[:ci], prefix, *good[ci + 1 :]]

    # 0. control: untouched chunk is accepted.
    code, prefix, err = receipt(base, "control")
    jcode, reason = join(with_chunk(prefix))
    control_ok = code == 0 and jcode == 0
    print(
        f"{'pass' if control_ok else 'FAIL'}  control: untouched chunk {ci} accepted" if control_ok else f"FAIL  control: {err} {reason}",
        flush=True,
    )

    # 1. an assumed statement is swapped for a different one.
    a, b = next((x, y) for x in stubs for y in stubs if x[2]["levelParams"] == y[2]["levelParams"] and x[2]["type"] != y[2]["type"])
    p1 = str(tdir / "t1.ndjson")
    ch.write(p1, [(a[0], "axiom", dict(a[2], type=b[2]["type"]))])
    code, prefix, _ = receipt(p1, "t1")
    jcode, reason = join(with_chunk(prefix))
    record_fn("assumed statement changed (used)", jcode != 0, f"kernel exit {code}; join: {reason}")

    # 1b. false statement assumed for a theorem this chunk does not use.
    by_name = {v: k for k, v in ch.names.items()}
    declared = {ch.names[d[2]["name"]] for d in ch.decls if d[1] != "inductive"}
    victim = next(
        (full, head, last)
        for d in first.decls
        if d[1] == "thm" and not d[2]["levelParams"]
        for full in [first.names[d[2]["name"]]]
        for head, _, last in [full.rpartition(".")]
        if head in by_name and full not in declared and last.replace("_", "").isalnum()
    )
    full, head, last = victim
    lines: list[str] = []
    idx = by_name.get(full)
    if idx is None:
        idx = max(ch.names) + 1
        lines.append(json.dumps({"in": idx, "str": {"pre": by_name[head], "str": last}}, separators=(",", ":")))
    # Pick a stub type different from the victim theorem's own statement.
    victim_decl = next(d for d in first.decls if d[1] == "thm" and first.names[d[2]["name"]] == full)
    alt_stub_ty = next(s[2]["type"] for s in stubs if not s[2]["levelParams"] and s[2]["type"] != victim_decl[2]["type"])
    lines.append(json.dumps({"axiom": {"isUnsafe": False, "levelParams": [], "name": idx, "type": alt_stub_ty}}, separators=(",", ":")))
    p1b = str(tdir / "t1b.ndjson")
    ch.write(p1b, extra=lines)
    code, prefix, _ = receipt(p1b, "t1b")
    jcode, reason = join(with_chunk(prefix))
    record_fn(
        "false statement assumed for a proven theorem",
        code == 0 and jcode != 0 and "differs from the theorem proved earlier" in reason,
        f"`{full}` assumed with another statement; kernel exit {code}; join: {reason}",
    )

    # 2. a brand new axiom is smuggled in.
    new_name = max(ch.names) + 1
    stub_ty = next(s[2]["type"] for s in stubs if not s[2]["levelParams"])
    extra = [
        json.dumps({"in": new_name, "str": {"pre": 0, "str": "smuggled_assumption"}}, separators=(",", ":")),
        json.dumps({"axiom": {"isUnsafe": False, "levelParams": [], "name": new_name, "type": stub_ty}}, separators=(",", ":")),
    ]
    p2 = str(tdir / "t2.ndjson")
    ch.write(p2, extra=extra)
    code, prefix, _ = receipt(p2, "t2")
    jcode, reason = join(with_chunk(prefix))
    record_fn("new axiom smuggled in", code == 0 and jcode != 0 and "neither permitted nor the statement" in reason, f"join: {reason}")

    # 3. circular order: chunk admitted before the chunk proving what it assumes.
    order = list(good)
    order[0], order[ci] = order[ci], order[0]
    jcode, reason = join(order)
    record_fn("chunks out of order (circular)", jcode != 0 and "neither permitted nor the statement" in reason, f"join: {reason}")

    # 4. a definition is quietly changed to another value of the exact same type.
    done = False
    defs = [d for d in ext if d[1] == "def"]
    for tried, d in enumerate(reversed(defs), 1):
        other = next(
            (
                o
                for o in defs
                if o[0] < d[0]
                and o[2]["type"] == d[2]["type"]
                and o[2]["levelParams"] == d[2]["levelParams"]
                and o[2]["value"] != d[2]["value"]
            ),
            None,
        )
        if other is None:
            continue
        p4 = str(tdir / "t4.ndjson")
        ch.write(p4, [(d[0], "def", dict(d[2], value=other[2]["value"]))])
        code, prefix, _ = receipt(p4, "t4")
        if code == 0:
            jcode, reason = join(with_chunk(prefix))
            record_fn("definition changed", jcode != 0 and "differs from the earlier one" in reason, f"join: {reason}")
            done = True
            break
        if tried >= 25:
            break
    if not done:
        record_fn("definition changed", False, "no altered definition got past the kernel")

    # 5. a proof is replaced by the proof of something else: kernel must refuse.
    own_thm = next(d for d in own if d[1] == "thm")
    other_thm = next(
        d
        for d in own
        if d[1] == "thm"
        and d[2]["type"] != own_thm[2]["type"]
        and d[2]["value"] != own_thm[2]["value"]
        and d[2]["levelParams"] == own_thm[2]["levelParams"]
    )
    p5 = str(tdir / "t5.ndjson")
    ch.write(p5, [(own_thm[0], "thm", dict(own_thm[2], value=other_thm[2]["value"]))])
    code, prefix, _ = receipt(p5, "t5")
    jcode, reason = join(with_chunk(prefix))
    record_fn("wrong proof", code != 0 and jcode != 0 and "no kernel acceptance" in reason, f"kernel exit {code}; join: {reason}")

    # 6. unknown field in a line: bookkeeper must refuse with exit 2.
    p6 = str(tdir / "t6.ndjson")
    ch.write(p6, [(own_thm[0], "thm", dict(own_thm[2], sneaky=1))])
    code, _, err = receipt(p6, "t6", kernel=False)
    record_fn("unknown field in a line", code == 2, f"bookkeeper exit {code}: {err.strip()[:120]}")
    return control_ok


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true", help="run all 10 tamper cases on a self-contained 3-chunk fixture")
    ap.add_argument("--tables", help="splitter tables directory")
    ap.add_argument("--work", help="work directory")
    ap.add_argument("--chunk", type=int)
    args = ap.parse_args()

    bookkeeper, nanoda = os.environ["BOOKKEEPER"], os.environ["NANODA"]
    cleanup_root: Path | None = None
    if (args.self_test or not args.tables) and not args.work:
        cleanup_root = Path(tempfile.mkdtemp(prefix="splitcheck-tamper-"))
        args.work = str(cleanup_root)
        args.self_test = True

    try:
        good, ci, base, first_p, n_ext, tdir = prepare_chunks(args, bookkeeper, nanoda)
        results: list[tuple[str, bool, str]] = []

        def record(name: str, rejected: bool, detail: str) -> None:
            results.append((name, rejected, detail))
            print(f"{'pass' if rejected else 'FAIL'}  {name}: {detail}", flush=True)

        control_ok = run_classic_cases(bookkeeper, nanoda, good, ci, base, first_p, n_ext, tdir, record)
        run_extra_phase4_cases(bookkeeper, nanoda, good, ci, tdir, record)

        bad = [r for r in results if not r[1]]
        print(f"\n{len(results) - len(bad)} of {len(results)} tampered proofs rejected; control {'accepted' if control_ok else 'FAILED'}")
        sys.exit(1 if bad or not control_ok else 0)
    finally:
        if cleanup_root is not None:
            shutil.rmtree(cleanup_root, ignore_errors=True)


if __name__ == "__main__":
    main()
