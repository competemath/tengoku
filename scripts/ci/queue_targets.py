#!/usr/bin/env python3
"""queue_targets.py <base> <head> [--regenerate] — what the merge queue must build.
Clones each touched library's corpus (schemas/sources.json `corpora`) at its
pinned commit into corpora/<library>, runs the generator for every
(library, source_path) the group adds to staging, and prints the candidate
module names, one per line. With --regenerate it regenerates the real modules
of every touched library instead (for the derived-files diff)."""

from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path

from _git import (
    ROOT,
    added_lines,
    annotation,
    changed_files,
    clash_suffix,
    fail,
    garbled,
    library_of,
    library_of_module,
    load_schema,
    match,
    module_name,
    pascal,
    plain,
    run,
    unplaced,
)
from evolution_check import _read_intake_manifests, check_allowed_paths, detect_evolution_class, is_evolution_sync
from restructure_check import is_restructure
from roots_check import added_reports
from studied_check import is_studied
from tag_check import is_tag, module_of

base, head = sys.argv[1], sys.argv[2]
regenerate = "--regenerate" in sys.argv
if is_restructure(
    base, head
):  # the move of the seed (scripts/restructure.py): the PR gate recomputed it; the cache build compiles it, not the queue
    print("restructure group: nothing for the queue to build or regenerate", file=sys.stderr)
    sys.exit(0)
# Evolution-seed and evolution-promote: enforce the exact same strict intake-namespace affirmative allowlist as
# `evolution_check.py` (with real base/head manifests so no unrelated namespace or trusted/schema file can enter),
# and emit the concrete Lean build target so the merge queue ACTUALLY compiles and axiom-checks every evolution PR
# (`Tengoku.Seed` for seed on `evolution/*`; `Tengoku.All` for promote on `main`, seeded from the SLSA-attested
# evolution cache by `queue-gate.yml`). Under `--regenerate`, no tier/studied files may be touched so there is nothing
# for `scripts/generate.py` to regenerate.
# Evolution-sync (targeting permanent `evolution` only, tree byte-identical to verified live `origin/main`):
# checked before `detect_evolution_class` because post-graduation `origin/main` carries Bump N's `graduation.json`.
# Every file already passed `main`'s merge queue; nothing new to regenerate or compile as a candidate.
if is_evolution_sync(base, head):
    print("evolution-sync group: tree matches origin/main; no new Lean targets to build or regenerate", file=sys.stderr)
    sys.exit(0)
_evo_files = changed_files(base, head)
_evo_cls, _evo_id = detect_evolution_class(_evo_files)
if _evo_cls is not None and _evo_id is not None:
    _base_manifests = _read_intake_manifests(base)
    _head_manifests = _read_intake_manifests(head) if _evo_cls == "evolution-promote" else None
    _evo_bad = check_allowed_paths(_evo_cls, _evo_id, _evo_files, base_manifests=_base_manifests, head_manifests=_head_manifests)
    if _evo_bad:
        fail(f"{_evo_cls} ({_evo_id}) touches disallowed paths:\n  " + "\n  ".join(_evo_bad[:10]))
    if not regenerate:
        # `Tengoku.Seed.Init` is a real module present in every Mathlib seed (unlike non-existent `Tengoku.Seed`):
        # compiling and axiom-checking it in the merge queue proves the new toolchain, lakefile, and seed layout work
        # before the resumable cache build compiles all ~8,000 seed modules.
        print("Tengoku.All" if _evo_cls == "evolution-promote" else "Tengoku.Seed.Init")
    sys.exit(0)
# tags written into existing modules (scripts/ci/tag_check.py): the queue builds exactly those modules; they are no records and no derived files
if is_tag(base, head):
    if not regenerate:
        print("\n".join(module_of(p) for _, p in changed_files(base, head)))
    sys.exit(0)
# a STUDIED PR (scripts/ci/studied_check.py): its theorems are modules, not records; the queue builds exactly the modules the PR adds (sealed, axioms checked)
if is_studied(base, head):
    if not regenerate:
        print(
            "\n".join(
                module_of(p)
                for st, p in changed_files(base, head)
                if st == "A" and re.fullmatch(r"Tengoku/Studied/[^/]+/S[0-9a-f]{12}\.lean", p)
            )
        )
    sys.exit(0)
corpora = load_schema("sources.json").get("corpora", {})


def corpus_dir(lib: str) -> Path:
    spec = corpora.get(lib)
    if not spec:
        fail(f"{lib}: no corpus in schemas/sources.json; its records cannot be compiled")
    d = ROOT / "corpora" / lib
    if not (d / ".git").exists():
        d.parent.mkdir(exist_ok=True)
        subprocess.run(["git", "clone", "-q", "--filter=blob:none", spec["repo"], str(d)], check=True)
        subprocess.run(["git", "-C", str(d), "checkout", "-q", spec["commit"]], check=True)
        print(f"corpus {lib}: {spec['repo']} @ {spec['commit'][:12]}", file=sys.stderr)
    return d / spec.get("path", "")  # `path`: the Lake project inside a repository of several (anthropics/formal-math: zeta23/)


def generate(lib: str, extra: list[str]) -> None:
    cmd = [sys.executable, "scripts/generate.py", "--corpus", str(corpus_dir(lib)), "--libraries", lib, *extra]
    r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    sys.stderr.write(plain(r.stdout[-2000:] + r.stderr[-2000:]))  # the generator prints record names from the PR
    if r.returncode != 0:
        fail(f"generate.py failed for {lib}: {' '.join(extra)}")


# An intake library (a factory bundle: scripts/ci/intake_check.py) has no records to generate from: its modules ARE the content. The
# queue builds the library root and skips generation and the derived-files comparison for it.
intake: set[str] = set()
razed: set[str] = set()
for st, p in changed_files(base, head):
    m = re.fullmatch(r"data/intake/([^/]+)/manifest\.jsonl", p)
    if m and st != "D":
        intake.add(m.group(1))
    elif m:  # a raze PR (scripts/ci/raze_check.py) that removes a whole library deletes its manifest: there is no root to build, `Tengoku.All` is built after
        razed.add(m.group(1))
intake_ns = {pascal(lib) for lib in intake}
# A razed library has nothing to regenerate either: a registered library that is also an intake bundle (navier-stokes-euler) would otherwise be regenerated from its corpus for the
# modules the raze deletes, and the generator rewrites Tengoku/All.lean as it would write it, which is not what the raze edits (2026-10-16, tengoku#579: ejected at this check)
gone_ns = intake_ns | {pascal(lib) for lib in razed}
# A library that is an intake bundle at the BASE has no generator either when the group is a SCOPE-FIX PR (scripts/ci/scope_fix_check.py): nothing but existing `.lean` modules of intake libraries,
# modified in place, no manifest touched, so the manifests of the group do not name them. Registered with a corpus as well (lean-pool, zflean), such a library was regenerated from no records and
# every module came out deleted (2026-10-18, tengoku#601: "regenerated derived files differ from the PR", 64 files, 20,302 deletions). Only that shape: a promotion that also edits a module of
# such a library is still regenerated (Gitar on tengoku#613), and so is any group of another shape. The class gate (scripts/ci/classify.py) is what lets such a PR exist at all.
intake_at_base = {
    pascal(m.group(1))
    for p in run("ls-tree", "-r", "--name-only", base, "data/intake").split("\n")
    if (m := re.fullmatch(r"data/intake/([^/]+)/manifest\.jsonl", p))
}
group = changed_files(base, head)
if group and all(st == "M" and (m := re.fullmatch(r"Tengoku/([^/]+)/.+\.lean", p)) and m.group(1) in intake_at_base for st, p in group):
    gone_ns |= intake_at_base
# A ROOTS PR (scripts/ci/roots_check.py) edits the modules of intake libraries in place, and a manifest only when a record's name starts with a root. A library whose roots have no
# record has no manifest in the group, so it was regenerated from its corpus and came out deleted (2026-11-13, tengoku#797 wave 2: Toric/Hopf/GrpAlg.lean, 50 deletions). The libraries of
# the reports the group adds, and the libraries of the dependents that open them (62 modules of NavierStokesEuler use LeanPool's names), are skipped, but only while every change the group makes under the library is an existing `.lean` module modified in place (the shape of a roots PR; Gitar on
# tengoku#821: the group is the diff of all the PRs in it, and a module added or a file that is no module beside the report is regenerated as before). Every other library is regenerated.
OPEN_MARK = re.compile(r" ?namespace (Tengoku\.[A-Za-z0-9_.]+) end \1 open \1 ?")  # what roots_tree.place_mark writes
OPEN_NOTE = re.compile(r"^-- Tengoku: opens Tengoku\.[A-Za-z0-9_.]+: .*\n", re.M)  # and the note it appends


def only_opens(path: str) -> bool:
    """Whether the group's change to this module is nothing but the generated `namespace X end X open X` and its note: without them, the module is what it was at the base."""
    after = OPEN_NOTE.sub("", OPEN_MARK.sub("", run("show", f"{head}:{path}", check=False)))
    return after.rstrip("\n") == run("show", f"{base}:{path}", check=False).rstrip(
        "\n"
    )  # roots_tree ends a module with a newline before its note (Gitar on #823)


# In a group that adds a ROOTS report, an intake library the group changes only in place is not regenerated (see tengoku#821, #823): the libraries of the reports (their modules are the roots
# script's output, which the roots gate recomputed) and the dependents, whose modules gain nothing but the generated `open` of a renamed library (roots_tree.dependents: 62 modules of
# NavierStokesEuler use LeanPool's names). A dependent module with any other change is regenerated as before, and so is a module added or a file that is no module (Gitar on #821, #823).
reported = set(added_reports(base, head)) & intake_at_base
for lib in sorted(intake_at_base if reported else set()):
    mine = [(st, p) for st, p in group if p == f"Tengoku/{lib}.lean" or p.startswith(f"Tengoku/{lib}/")]
    if mine and all(st == "M" and p.endswith(".lean") and (lib in reported or only_opens(p)) for st, p in mine):
        gone_ns.add(lib)
work: dict[str, dict[str, set[str]]] = {}  # library -> source path -> names this group adds to staging
left_out: dict[str, set[str]] = {}  # library -> garbled records the generator leaves out (they stay in staging)
touched: set[str] = set()  # libraries with any data change (staging or trusted)
for st, p in changed_files(base, head):
    if match(p, ["data/staging/*.jsonl", "data/staging/*/*.jsonl"]):
        lib = library_of(p)
        touched.add(lib)
        for _, text in added_lines(base, head, p):
            try:
                r = json.loads(text)
            except Exception:
                continue
            if "tombstone" in r or not r.get("source_path") or not r.get("name"):
                continue
            if garbled(r):
                left_out.setdefault(lib, set()).add(r["name"])
                continue
            work.setdefault(lib, {}).setdefault(r["source_path"], set()).add(r["name"])
    elif match(p, ["data/trusted/*.jsonl"]):
        touched.add(library_of(p))
    elif regenerate:
        lib = library_of_module(p, corpora)
        if lib and pascal(lib) not in gone_ns:
            touched.add(lib)  # a derived module edited by hand is caught by regenerating its library

if regenerate:
    for lib in sorted(touched):
        if lib in corpora:
            generate(lib, [])
    sys.exit(0)


targets: list[str] = []
for lib, names in sorted(left_out.items()):
    msg = f"{lib}: {len(names)} record(s) garbled when banked (U+FFFD) are not compiled; they stay in staging and are never promoted: "
    print("::warning::" + annotation(msg + ", ".join(sorted(names)[:5])), file=sys.stderr)  # the names come from the PR
for lib, paths in sorted(work.items()):
    if lib not in corpora:
        print(f"::warning::{lib}: no corpus, records are data only and not compiled", file=sys.stderr)
        continue
    for sp, names in sorted(paths.items()):
        # Only the group's own staging records join the trusted ones: an older, still-broken staging
        # record of the same source file ejected a clean PR in the sandbox.
        generate(lib, ["--candidate", sp, "--candidate-names", ",".join(sorted(names))])
    cands = sorted((ROOT / "Tengoku" / pascal(lib)).rglob("_candidate_*.lean"))
    for cand in cands:
        targets.append(".".join(cand.relative_to(ROOT).with_suffix("").parts))
    # A record that no candidate module declares would skip the build and the axioms check alike, and the
    # group would pass on nothing (the build step treats an empty target list as a tooling-only group).
    missing = unplaced({n for names in paths.values() for n in names}, [c.read_text() for c in cands], clash_suffix(lib))
    if missing:
        fail(f"{lib}: {len(missing)} record(s) this group adds are in no module the queue compiles: {', '.join(missing[:5])}")
for lib in sorted(touched - set(work)):
    if lib in corpora:
        targets.append(f"Tengoku.{pascal(lib)}")  # tombstones: rebuild the library's modules
# An EXTEND PR (the next part of a library that arrived in parts, scripts/ci/intake_check.py): the earlier parts are in the tree and in the cache, so the queue builds
# and scans the part's own modules. The library's root would re-check every declaration of every earlier part: the cost of the whole library at each part.
extend_ns = {pascal(m.group(1)) for _, p in changed_files(base, head) if (m := re.fullmatch(r"data/intake/([^/]+)/parts/\d{3}\.json", p))}
targets += [f"Tengoku.{ns}" for ns in sorted(intake_ns - extend_ns)]
for st, p in changed_files(base, head):
    m = re.fullmatch(r"Tengoku/([^/]+)/(.+)\.lean", p)
    if st == "A" and m and m.group(1) in extend_ns:
        targets.append(module_name(p[: -len(".lean")]))
# A scope-fix PR (scripts/ci/scope_fix_check.py) modifies existing modules of an intake library: the queue builds that library again, with its axiom
# check and leak report, as it did when the library arrived.
for st, p in changed_files(base, head):
    m = re.fullmatch(r"Tengoku/([^/]+)/.+\.lean", p)
    if st == "M" and m and m.group(1) in intake_at_base:
        targets.append(f"Tengoku.{m.group(1)}")
print("\n".join(dict.fromkeys(targets)))
