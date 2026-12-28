#!/usr/bin/env python3
"""credits.py <base> <head> — nobody's name comes off.
Any removed or changed line carrying an authorship or provenance marker fails.
Scripts, workflows and schemas are exempt: they mention the marker keys by
name (a fixture record in selftest.sh tripped this in the sandbox). Seeded
modules, data, docs and licences are covered. One exception: deleting the whole data
file of a source taken off the allowlist (_git.deregistered), whose records must leave
the tree with their credits. The other: a RAZE PR (scripts/ci/raze_check.py judges it) takes the modules of an intake library out of the tree, and their credit lines go with them:
the files it deletes, and the manifest lines of the modules whose files it deletes (the corrected bundle that brings the modules back carries its own).
A ROOTS PR (scripts/ci/roots_check.py judges it) renames declarations: a manifest record that changes in its name and statement only, with every other field (source_url, authors, …) as it was, has lost no credit."""

from __future__ import annotations

import json
import re
import sys
from collections import Counter

from _git import (
    added_lines,
    added_lines_for,
    blob,
    changed_files,
    deregistered,
    fail,
    match,
    module_stem,
    pascal,
    read_blobs_bytes,
    removed_lines,
    removed_lines_for,
)

EXEMPT = ["scripts/*", ".github/*", "schemas/*", "*.py", "*.sh", "*.toml", "*.yml", "*.yaml", "*.json", "README.md"]
# "README.md" is the ROOT file only (the pattern has no wildcard): the project's front page is prose, and a rewrite of the paragraph that explains the
# `Author:` convention was refused as a removed credit (tengoku#559, the maintainer's decision). A README.md anywhere else is covered, and a credit line
# moved INTO the root README is not kept (an exempt file is no home for a credit).
CREDIT = re.compile(r"(Authors?:|@author|\bCredit|Copyright|\"source_url\"|\"added_by\"|\"author\"|\"authors\")", re.I)
# In Markdown only the human attribution markers count: a JSON key inside a code example
# (the README's record-shape block carried `"source_url": "..."`) is not a provenance line.
CREDIT_MD = re.compile(r"(Authors?:|@author|Copyright)", re.I)
base, head = sys.argv[1], sys.argv[2]
promotion = "--promotion" in sys.argv  # the bot moves staging records to trusted: the credit travels with them
restructure = (
    "--restructure" in sys.argv
)  # the seed moves into Tengoku/Seed/: a credit line is not removed while it is in the file at its new path
raze = "--raze" in sys.argv  # a removal of intake modules: the credit lines of what is deleted go with it (and nothing else)
roots = (
    "--roots" in sys.argv
)  # a roots PR renames declarations: a manifest record whose provenance is untouched (everything but name and statement) has lost no credit
evolution_seed = "--evolution-seed" in sys.argv  # seeds an evolution/* branch: swaps Tengoku/Seed and clears prior-toolchain intake bundles
evolution_promote = (
    "--evolution-promote" in sys.argv
)  # graduates evolution/* -> main: swaps Tengoku/Seed and updates re-bumped intake modules/manifests
evo_mode = evolution_seed or evolution_promote
files = changed_files(base, head)
get_added = added_lines_for if evo_mode else added_lines
get_removed = removed_lines_for if evo_mode else removed_lines
evo_deleted_intake_libs: set[str] = set()
evo_deleted_intake_ns: set[str] = set()
if evolution_seed:
    for st0, p0 in files:
        if st0 == "D" and (m0 := re.fullmatch(r"data/intake/([^/]+)/manifest\.jsonl", p0)):
            evo_deleted_intake_libs.add(m0.group(1))
    evo_deleted_intake_ns = {pascal(lib) for lib in evo_deleted_intake_libs}


def _manifest_has_provenance(raw: bytes | None) -> bool:
    """Return True iff `raw` is a non-empty JSONL manifest where every record carries non-empty `source_url` provenance."""
    if not raw:
        return False
    count = 0
    for line in raw.decode("utf-8", errors="replace").splitlines():
        s = line.strip()
        if not s:
            continue
        try:
            rec = json.loads(s)
        except ValueError:
            return False
        if not isinstance(rec, dict):
            return False
        su = rec.get("source_url")
        if not isinstance(su, str) or not su.strip():
            return False
        count += 1
    return count > 0


evo_refreshed_intake_libs: set[str] = set()
evo_upstream_updated_ns: set[str] = set()
if evolution_promote:
    # Intake manifests refreshed on the new toolchain carry regenerated `data/intake/<lib>/manifest.jsonl`
    # (whose `toolchain` field updated), verified by `evolution_check.py`. Only libraries whose `head`
    # manifest exists, is non-empty, and preserves `source_url` provenance on every record qualify;
    # Lean modules (`Tengoku/<Lib>/**`), `NOTICE`, `LICENSE*`, `docs/**`, `data/trusted/**`, and
    # `Tengoku/EquationalTheories/**` keep strict credit-line preservation (with only deleted files of
    # declared `upstream-updates.json` libraries exempt).
    cand_manifests = [
        (m0.group(1), p0) for st0, p0 in files if st0 != "D" and (m0 := re.fullmatch(r"data/intake/([^/]+)/manifest\.jsonl", p0))
    ]
    manifest_blobs = read_blobs_bytes(head, [p0 for _, p0 in cand_manifests], roots=("data/intake",), label="credits")
    for lib, p0 in cand_manifests:
        if _manifest_has_provenance(manifest_blobs.get(p0)):
            evo_refreshed_intake_libs.add(lib)
    for st0, p0 in files:
        if st0 != "D" and re.fullmatch(r"data/evolution/[^/]+/upstream-updates\.json", p0):
            raw_up = blob(head, p0)
            if raw_up:
                try:
                    up_doc = json.loads(raw_up.decode("utf-8"))
                except (UnicodeDecodeError, ValueError):
                    up_doc = None
                if isinstance(up_doc, dict) and isinstance(up_doc.get("libraries"), dict):
                    for ulib in up_doc["libraries"]:
                        if ulib in evo_refreshed_intake_libs:
                            evo_upstream_updated_ns.add(pascal(ulib))
razed_files: set[str] = set()
if raze:
    razed_files = {p for st, p in files if st == "D" and re.fullmatch(r"Tengoku/.+\.lean", p)}


def provenance_key(text: str) -> str | None:
    """A manifest record without its name and statement: what carries the credit (source, authors, toolchain, …); None when the line is not a JSON object."""
    try:
        rec = json.loads(text)
    except Exception:
        return None
    if not isinstance(rec, dict):
        return None
    rec.pop("name", None)
    rec.pop("statement", None)
    return json.dumps(rec, sort_keys=True, ensure_ascii=False)


roots_gained: dict[str, Counter[str]] = {}


def renamed_record(path: str, text: str) -> bool:
    """Whether this removed manifest line has a successor in the PR that differs in name and statement only (each gained record covers one removal)."""
    if path not in roots_gained:
        roots_gained[path] = Counter(k for _, t in added_lines(base, head, path) if (k := provenance_key(t)) is not None)
    key = provenance_key(text)
    if key is None or roots_gained[path][key] <= 0:
        return False
    roots_gained[path][key] -= 1
    return True


def razed_record(text: str) -> bool:
    """Whether this removed manifest line is the record of a module whose file this PR deletes."""
    try:
        mod = json.loads(text).get("module")
    except Exception:
        return False
    return isinstance(mod, str) and f"{module_stem(mod)}.lean" in razed_files


# A record whose credit line still exists anywhere at HEAD is fine, even if the exact bytes
# changed (the promote bot rewrites a staging file's remaining records when it lifts one out,
# which can reorder or reformat lines it never touched content-wise — found live: two records
# untouched by a promotion of a THIRD record in the same per-PR batch file were flagged as
# "removed" purely because the rewrite re-serialised them with different bytes at a new
# position). "Moved" (promoted to trusted) and "still staged" both count as present.
moved: set[tuple[str, str]] = set()
if promotion:
    for st, p in files:
        if match(p, ["data/trusted/*.jsonl", "data/staging/*.jsonl", "data/staging/*/*.jsonl"]):
            for _, text in added_lines(base, head, p):
                try:
                    r = json.loads(text)
                except Exception:
                    continue
                moved.add((str(r.get("name")), str(r.get("source_url"))))


def moved_lines(path: str) -> set[str]:
    """The lines of a seeded file at its new place, Tengoku/Seed/<same path> (nothing for any other path)."""
    if not (restructure and path.startswith("Tengoku/")):
        return set()
    text = blob(head, "Tengoku/Seed/" + path[len("Tengoku/") :])
    return set(text.decode("utf-8", "replace").split("\n")) if text is not None else set()


# A credit line that a Markdown file loses and another Markdown file gains, verbatim, has moved, not gone (the README's credit example moved to
# docs/credit.md, 2026-10-07). Only Markdown: a credit in a module or a record never travels this way. Counted per occurrence: a line gained
# once covers one removal, so two files losing the same line need it gained twice.
md_added: Counter[str] = Counter()
for st, p in files:
    if p.endswith(".md") and st != "D" and not match(p, EXEMPT) and not (evo_mode and p == "SEED.md"):
        md_added.update(text.strip() for _, text in get_added(base, head, p) if CREDIT_MD.search(text))


def moved_in_markdown(path: str, text: str) -> bool:
    """Whether this removed Markdown line is covered by a verbatim gain elsewhere in Markdown (each gain covers one removal)."""
    key = text.strip()
    if not path.endswith(".md") or md_added[key] <= 0:
        return False
    md_added[key] -= 1
    return True


def terminator_split(text: str) -> str:
    """The line without a docstring terminator at its end (`... credit. -/` is `... credit.`), or "" when it does not end with one."""
    core = text.rstrip()
    return core[:-2].rstrip() if core.endswith("-/") and len(core) > 2 else ""


hits = []
evo_check_items: list[tuple[str, str]] = []
for st, p in files:
    if st == "A" or match(p, EXEMPT) or (st == "D" and deregistered(base, p)):
        continue
    if raze and st == "D" and (p in razed_files or re.fullmatch(r"data/intake/[^/]+/.+", p)):
        continue  # a deleted module, or the data of a whole library that is razed
    if evo_mode and (
        p == "Tengoku/Seed.lean"
        or p.startswith("Tengoku/Seed/")
        or p in ("SEED.md", "Tengoku.lean")
        or (st == "D" and p.startswith("widget/"))
    ):
        continue  # Mathlib upstream seed refresh (Tengoku/Seed, Tengoku.lean, SEED.md, and dropped widget assets)
    if evolution_seed and st == "D":
        if (m_in := re.fullmatch(r"data/intake/([^/]+)/.+", p)) and m_in.group(1) in evo_deleted_intake_libs:
            continue
        if (m_ns := re.fullmatch(r"Tengoku/([^/]+)(?:/.*|\.lean)", p)) and m_ns.group(1) in evo_deleted_intake_ns:
            continue  # only intake bundles cleared by evolution-seed (backed by a deleted manifest) are exempt
    if evolution_promote:
        if (m_in := re.fullmatch(r"data/intake/([^/]+)/manifest\.jsonl", p)) and m_in.group(1) in evo_refreshed_intake_libs:
            continue  # refreshed manifest whose head records all preserve `source_url` provenance
        if st == "D" and (m_ns := re.fullmatch(r"Tengoku/([^/]+)(?:/.*|\.lean)", p)) and m_ns.group(1) in evo_upstream_updated_ns:
            continue  # deleted old upstream file of a library declared in upstream-updates.json
    if evo_mode:
        evo_check_items.append((st, p))
        continue
    rx = CREDIT_MD if p.endswith(".md") else CREDIT
    kept = moved_lines(p) if st == "D" else set()
    # A docstring that gets a line added at its end (the isnad tagger's `@isnad1 ...`) loses its ` -/` on the line that carried it; if that line carries a marker (an ordinary "credit" in
    # the sentence, tengoku#539), it counts as changed, though its text is still there. A line whose text survives VERBATIM as a gained line, with only the terminator gone, has lost nothing.
    # Per occurrence, as the Markdown move above: one gained line covers one removal.
    gained: Counter[str] = Counter()
    if p.endswith(".lean") and st != "D":
        gained.update(t.rstrip() for _, t in get_added(base, head, p))
    for no, text in get_removed(base, head, p):
        if not rx.search(text) or text in kept or moved_in_markdown(p, text):
            continue
        core = terminator_split(text)
        if core and gained[core] > 0:
            gained[core] -= 1
            continue
        if raze and re.fullmatch(r"data/intake/[^/]+/manifest\.jsonl", p) and razed_record(text):
            continue
        if roots and re.fullmatch(r"data/intake/[^/]+/manifest\.jsonl", p) and renamed_record(p, text):
            continue
        if promotion and match(p, ["data/staging/*.jsonl", "data/staging/*/*.jsonl"]):
            try:
                r = json.loads(text)
            except Exception:
                r = {}
            if (str(r.get("name")), str(r.get("source_url"))) in moved:
                continue  # same name and provenance still present (promoted, or just reformatted in place)
            hits.append(f"{p}:{no}: staging record removed without an identical trusted record ({r.get('name')})")
            continue
        hits.append(f"{p}:{no}: {text.strip()[:120]}")

if evo_check_items:
    # Batch-fetch base and head blobs in two promisor-aware `cat-file --batch` calls so checking all 40k+
    # upgraded Lean modules on `evolution-promote` completes in seconds while keeping 100% strict credit preservation.
    base_blobs = read_blobs_bytes(base, [p for _, p in evo_check_items], label="credits")
    head_blobs = read_blobs_bytes(head, [p for st, p in evo_check_items if st != "D"], label="credits")
    for st, p in evo_check_items:
        if p not in base_blobs:
            hits.append(f"{p}:0: could not read base blob at {base[:12]}")
            continue
        if st != "D" and p not in head_blobs:
            hits.append(f"{p}:0: could not read head blob at {head[:12]}")
            continue
        rx = CREDIT_MD if p.endswith(".md") else CREDIT
        base_lines = base_blobs[p].decode("utf-8", "replace").splitlines()
        head_lines = head_blobs[p].decode("utf-8", "replace").splitlines() if st != "D" else []
        head_exact = Counter(head_lines)
        # Pass 1: consume verbatim matches first so no single head line can cover two removed credit lines.
        unmatched: list[tuple[int, str]] = []
        for no, text in enumerate(base_lines, 1):
            if not rx.search(text):
                continue
            if head_exact[text] > 0:
                head_exact[text] -= 1
                continue
            unmatched.append((no, text))
        # Pass 2: only remaining unconsumed head lines may satisfy a docstring terminator split (`... credit. -/`).
        rem_rstripped: Counter[str] = Counter()
        if p.endswith(".lean") and st != "D":
            for ln, cnt in head_exact.items():
                if cnt > 0:
                    rem_rstripped[ln.rstrip()] += cnt
        for no, text in unmatched:
            if moved_in_markdown(p, text):
                continue
            core = terminator_split(text)
            if core and rem_rstripped[core] > 0:
                rem_rstripped[core] -= 1
                continue
            hits.append(f"{p}:{no}: {text.strip()[:120]}")
if hits:
    fail("credit or provenance lines were removed or changed:\n  " + "\n  ".join(hits[:10]))
print("credits OK")
