#!/usr/bin/env python3
"""Tamper tests: every dishonest split must be refused.

Takes a work directory where `pipeline.py plan` and `pipeline.py chunks` have already passed, re-emits one
chunk, damages it in a way a cheating splitter might, and checks that the kernel or the bookkeeper says no.
A test passes when the tampered proof is REJECTED for the expected reason.

    SPLITTER=... BOOKKEEPER=... NANODA=... tamper.py --tables T --work W [--chunk 3]
"""
import argparse
import json
import os
import subprocess
import sys

PERMITTED = "propext,Classical.choice,Quot.sound,Lean.trustCompiler,Lean.ofReduceBool,Lean.ofReduceNat,sorryAx"
PERMITTED_SET = set(PERMITTED.split(","))


def sh(cmd):
    p = subprocess.run(cmd, capture_output=True, text=True)
    return p.returncode, p.stdout, p.stderr


class Chunk:
    """A chunk file, parsed just enough to edit declarations."""

    def __init__(self, path):
        self.lines = open(path).read().splitlines()
        self.names, self.decls, self.exprs = {0: ""}, [], 0
        for i, raw in enumerate(self.lines):
            if raw.startswith('{"app"'):
                self.exprs += 1
                continue
            j = json.loads(raw)
            if "in" in j:
                body = j.get("str") or j.get("num")
                part = str(body["str"] if "str" in j else body["i"])
                pre = self.names[body["pre"]]
                self.names[j["in"]] = f"{pre}.{part}" if pre else part
            elif "ie" in j:
                self.exprs += 1
            else:
                kind = next((k for k in ("axiom", "def", "thm", "opaque", "quot", "inductive") if k in j), None)
                if kind:
                    self.decls.append((i, kind, j[kind]))

    def write(self, path, edits=None, extra=()):
        out = list(self.lines)
        for i, kind, body in edits or []:
            out[i] = json.dumps({kind: body}, separators=(",", ":"))
        with open(path, "w") as f:
            f.write("\n".join(out + list(extra)) + "\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tables", required=True)
    ap.add_argument("--work", required=True)
    ap.add_argument("--chunk", type=int)
    args = ap.parse_args()
    splitter, bookkeeper, nanoda = (os.environ[k] for k in ("SPLITTER", "BOOKKEEPER", "NANODA"))
    plan = json.load(open(os.path.join(args.work, "plan.json")))["chunks"]
    if len(plan) < 3:
        sys.exit("tamper: need a plan with at least 3 chunks")
    ci = args.chunk if args.chunk is not None else min(3, len(plan) - 1)
    good = [os.path.join(args.work, "receipts", f"c{c['chunk']:05d}") for c in plan]
    tdir = os.path.join(args.work, "tamper")
    os.makedirs(tdir, exist_ok=True)
    base = os.path.join(tdir, "base.ndjson")
    code, out, err = sh([splitter, "emit", args.tables, "--lo", str(plan[ci]["lo"]), "--hi", str(plan[ci]["hi"]), "--out", base])
    if code:
        sys.exit(f"tamper: emit failed: {err}")
    emit = json.loads(out)
    n_ext = emit["copied_decl_lines"] + emit["stub_decl_lines"]  # declaration lines come in original order: outside ones first
    ch = Chunk(base)
    ext, own = ch.decls[:n_ext], ch.decls[n_ext:]
    stubs = [d for d in ext if d[1] == "axiom" and ch.names[d[2]["name"]] not in PERMITTED_SET]

    def receipt(path, tag, kernel=True):
        prefix = os.path.join(tdir, tag)
        cmd = [bookkeeper, "receipt", path, "--out", prefix] + (["--nanoda", nanoda, "--threads", "4"] if kernel else [])
        code, _, err = sh(cmd)
        return code, prefix, err

    def join(prefixes):
        code, out, err = sh([bookkeeper, "join", "--permitted", PERMITTED, "--out", os.path.join(tdir, "t.bin"), "--report", os.path.join(tdir, "r.json")] + prefixes)
        try:
            return code, json.loads(out).get("reason") or ""
        except ValueError:
            return code, err.strip()

    def with_chunk(prefix):
        return good[:ci] + [prefix] + good[ci + 1 :]

    results = []

    def record(name, rejected, detail):
        results.append((name, rejected, detail))
        print(f"{'pass' if rejected else 'FAIL'}  {name}: {detail}", flush=True)

    # 0. control: the untouched chunk is accepted
    code, prefix, err = receipt(base, "control")
    jcode, reason = join(with_chunk(prefix))
    control_ok = code == 0 and jcode == 0
    print(f"{'pass' if control_ok else 'FAIL'}  control: untouched chunk {ci} accepted" if control_ok else f"FAIL  control: {err} {reason}", flush=True)

    # 1. an assumed statement is swapped for a different one (the kernel cannot notice: it is an assumption)
    pair = next(((a, b) for a in stubs for b in stubs if a[2]["levelParams"] == b[2]["levelParams"] and a[2]["type"] != b[2]["type"]), None)
    a, b = pair
    p = os.path.join(tdir, "t1.ndjson")
    ch.write(p, [(a[0], "axiom", dict(a[2], type=b[2]["type"]))])
    code, prefix, _ = receipt(p, "t1")
    jcode, reason = join(with_chunk(prefix))
    record("assumed statement changed (one the chunk uses)", jcode != 0, f"kernel exit {code} (it may notice, since a proof here uses it); join: {reason}")

    # 1b. the same lie about a theorem this chunk does not use, so no kernel can notice: only the bookkeeper can
    first = Chunk(os.path.join(tdir, "first.ndjson")) if sh([splitter, "emit", args.tables, "--lo", str(plan[0]["lo"]), "--hi", str(plan[0]["hi"]), "--out", os.path.join(tdir, "first.ndjson")])[0] == 0 else None
    by_name = {v: k for k, v in ch.names.items()}
    declared = {ch.names[d[2]["name"]] for d in ch.decls if d[1] != "inductive"}
    victim = None
    for d in first.decls:
        full = first.names[d[2]["name"]] if d[1] == "thm" else ""
        head, _, last = full.rpartition(".")
        if d[1] == "thm" and not d[2]["levelParams"] and head in by_name and full not in declared and last.replace("_", "").isalnum():
            victim = (full, head, last)
            break
    full, head, last = victim
    lines, idx = [], by_name.get(full)
    if idx is None:
        idx = max(ch.names) + 1
        lines.append(json.dumps({"in": idx, "str": {"pre": by_name[head], "str": last}}, separators=(",", ":")))
    lines.append(json.dumps({"axiom": {"isUnsafe": False, "levelParams": [], "name": idx, "type": next(s[2]["type"] for s in stubs if not s[2]["levelParams"])}}, separators=(",", ":")))
    p = os.path.join(tdir, "t1b.ndjson")
    ch.write(p, extra=lines)
    code, prefix, _ = receipt(p, "t1b")
    jcode, reason = join(with_chunk(prefix))
    record("false statement assumed for a proven theorem", code == 0 and jcode != 0 and "differs from the theorem proved earlier" in reason, f"`{full}` assumed with another theorem's statement; kernel accepted the chunk (exit {code}); join: {reason}")

    # 2. a brand new axiom is smuggled in
    new_name = max(ch.names) + 1
    extra = [
        json.dumps({"in": new_name, "str": {"pre": 0, "str": "smuggled_assumption"}}, separators=(",", ":")),
        json.dumps({"axiom": {"isUnsafe": False, "levelParams": [], "name": new_name, "type": next(s[2]["type"] for s in stubs if not s[2]["levelParams"])}}, separators=(",", ":")),
    ]
    p = os.path.join(tdir, "t2.ndjson")
    ch.write(p, extra=extra)
    code, prefix, _ = receipt(p, "t2")
    jcode, reason = join(with_chunk(prefix))
    record("new axiom smuggled in", code == 0 and jcode != 0 and "neither permitted nor the statement" in reason, f"kernel accepted the chunk (exit {code}); join: {reason}")

    # 3. circular order: a chunk is admitted before the chunk that proves what it assumes
    order = list(good)
    order[0], order[ci] = order[ci], order[0]
    jcode, reason = join(order)
    record("chunks out of order (circular)", jcode != 0 and "neither permitted nor the statement" in reason, f"join: {reason}")

    # 4. a definition is quietly changed in this chunk (to another value of the same type)
    done = False
    defs = [d for d in ext if d[1] == "def"]
    tried = 0
    for d in reversed(defs):
        other = next((o for o in defs if o[0] < d[0] and o[2]["type"] == d[2]["type"] and o[2]["levelParams"] == d[2]["levelParams"] and o[2]["value"] != d[2]["value"]), None)
        if other is None:
            continue
        tried += 1
        p = os.path.join(tdir, "t4.ndjson")
        ch.write(p, [(d[0], "def", dict(d[2], value=other[2]["value"]))])
        code, prefix, _ = receipt(p, "t4")
        if code == 0:  # the kernel is happy with the altered definition
            jcode, reason = join(with_chunk(prefix))
            record("definition changed", jcode != 0 and "differs from the earlier one" in reason, f"`{ch.names[d[2]['name']]}` given the body of `{ch.names[other[2]['name']]}`; kernel accepted; join: {reason}")
            done = True
            break
        if tried >= 25:
            break
    if not done:
        record("definition changed", False, f"no altered definition got past the kernel in {tried} tries, so the bookkeeper was not exercised")

    # 5. a proof is replaced by the proof of something else: the kernel must refuse
    t = own_thm = next(d for d in own if d[1] == "thm")
    other = next(d for d in own if d[1] == "thm" and d[2]["type"] != t[2]["type"] and d[2]["value"] != t[2]["value"] and d[2]["levelParams"] == t[2]["levelParams"])
    p = os.path.join(tdir, "t5.ndjson")
    ch.write(p, [(t[0], "thm", dict(t[2], value=other[2]["value"]))])
    code, prefix, _ = receipt(p, "t5")
    jcode, reason = join(with_chunk(prefix))
    record("wrong proof", code != 0 and jcode != 0 and "no kernel acceptance" in reason, f"`{ch.names[own_thm[2]['name']]}` given another theorem's proof; kernel exit {code}; join: {reason}")

    # 6. a line the format does not define (something one kernel might read and another ignore)
    t = own_thm
    p = os.path.join(tdir, "t6.ndjson")
    ch.write(p, [(t[0], "thm", dict(t[2], sneaky=1))])
    code, prefix, err = receipt(p, "t6", kernel=False)
    record("unknown field in a line", code == 2, f"bookkeeper exit {code}: {err.strip()[:120]}")

    bad = [r for r in results if not r[1]]
    print(f"\n{len(results) - len(bad)} of {len(results)} tampered proofs rejected; control {'accepted' if control_ok else 'FAILED'}")
    sys.exit(1 if bad or not control_ok else 0)


if __name__ == "__main__":
    main()
