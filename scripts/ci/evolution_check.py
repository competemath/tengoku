#!/usr/bin/env python3
"""evolution_check.py <base> <head> — fail-closed gate for Tengoku's protected Evolution Space (`evolution` / `evolution/*`).

Three dedicated PR classes keep Lean toolchain upgrades atomic, auditable, conflict-free across repeated
bumps, and strictly held to the same security and soundness bar as `main`:

  1. `evolution-sync` (ONLY allowed when base branch is permanent `evolution` — NEVER targeting `main`):
       - Synchronizes `evolution`'s tree identically to a live recent first-parent commit `M` on `origin/main`
         (`HEAD^{tree} == M^{tree}`) with zero `.github/`, `scripts/ci/`, `schemas/`, or `tools/` drift
         between `M` and `origin/main` tip, so `evolution` starts every new bump from `main`'s exact state
         with zero risk of rollback or smuggling.

  2. `evolution-seed` (ONLY allowed when base branch is permanent `evolution` or `evolution/<bump_id>`
     — NEVER targeting `main`):
       - Adds `data/evolution/<id>/seed.json` (owned solely by `@mikaelbashir14096545` in `.github/CODEOWNERS`).
       - Updates `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `Tengoku.lean`, `Tengoku/Seed/**`,
         `Tengoku/All.lean`, `SEED.md`, `LICENSE-THIRD-PARTY.md`, `NOTICE`, and removes prior-toolchain
         `Tengoku/<Lib>` + `data/intake/<Lib>` for libraries recorded verbatim in `seed.json.baseline_intake_counts`.
       - Recomputes `baseline_intake_counts` from `base` git objects so the 99.99% denominator can never be under-counted.
       - Requires a `feature_parity_proof` block proving ALL required Tengoku/Emissary tools (including `frugal`,
         `olean-export`, `splitcheck`, `gate2-vendor`, `TengokuAxioms/Extract/Isnad/Leak`, `CommandKeywords`)
         passed equivalence on `target_toolchain`.
       - Never touches `.github/`, `scripts/`, `tools/`, `schemas/`, `data/trusted/`, `data/staging/`, or `data/tentative/`.

  3. `evolution-promote` (ONLY allowed when targeting `main`):
       - Adds `data/evolution/<id>/graduation.json` (and optionally `upstream-updates.json`, `override.json`).
       - Enforces the exact 99.99% intake theorem preservation floor (`preserved * 10000 >= eligible * 9999`,
         pure integer arithmetic, zero float rounding) via per-library theorem-name intersection between `base`
         and `head` `data/intake/<lib>/manifest.jsonl`.
       - Libraries listed in `upstream-updates.json` are excluded from the denominator ONLY if their commit
         legitimately moved forward (`old_commit != new_commit`, matching `base` and `head` manifests/sources)
         and the library still ships non-empty theorems on `head`.
       - Waiver path: ONLY `data/evolution/<id>/override.json` (owned solely by `@mikaelbashir14096545` in
         CODEOWNERS), naming `approved_by == "mikaelbashir14096545"`, exact `approved_floor_bps`,
         `max_missing_theorems`, and `reason` (>= 20 chars). Live-verifies an active `APPROVED` review by
         `mikaelbashir14096545` on THIS exact `HEAD_SHA` containing `evolution-override: <bump_id>` via GitHub API.
       - Verifies `tengoku_tree_sha` + `data_intake_tree_sha` binding, `feature_parity_proof` completeness,
         `independent_check` zero-sorry / zero-non-standard-axiom proof, and forbids touching CI/gate files.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import threading
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime
from pathlib import Path
from typing import Any, NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import isnad_tag as tg  # noqa: E402
from _git import ROOT, blob, changed_files, fail, module_stem, pascal, read_blobs_bytes, run  # noqa: E402
from bundle_tar import write_tar  # noqa: E402
from lean_lex import code_only  # noqa: E402

VALID_GATE2_VIA = frozenset({"equal", "entails", "implies"})
FACTORY_REPO = "competemath/emissary-archangel"
FACTORY_INTAKE_WORKFLOWS = (
    f"{FACTORY_REPO}/.github/workflows/bump-library.yml",
    f"{FACTORY_REPO}/.github/workflows/bump-sharded.yml",
)


class LibraryManifest(NamedTuple):
    statements: dict[str, str]
    via: dict[str, str]
    modules: dict[str, str]
    toolchains: set[str]
    commits: set[str]
    base_records: dict[str, tuple[str, str, str]] = {}


EMPTY_MANIFEST = LibraryManifest({}, {}, {}, set(), set(), {})

BUMP_ID_RE = re.compile(r"^v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?$")
TOOLCHAIN_RE = re.compile(r"^leanprover/lean4:v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?$")
EVO_BRANCH_RE = re.compile(r"^(?:evolution|evolution/(v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?))$")
SYNC_PROTECTED_PATHS = (".github", "scripts/ci", "schemas", "tools")
SYNC_MAIN_SCAN_DEPTH = 200


def is_valid_evolution_branch(branch: str, bump_id: str) -> bool:
    """Return True iff `branch` is the permanent `evolution` branch or legacy `evolution/<bump_id>`."""
    return bool(BUMP_ID_RE.fullmatch(bump_id)) and branch in ("evolution", f"evolution/{bump_id}")


def _effective_base_ref() -> str:
    raw = (os.environ.get("PR_BASE_REF") or os.environ.get("TENGOKU_BRANCH_REF") or "").strip()
    return raw.removeprefix("refs/heads/")


SHA_RE = re.compile(r"^[0-9a-f]{40}$")
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
LIB_KEY_RE = re.compile(r"^[a-z0-9][a-z0-9-]{0,127}$")
TIER_COMPAT_PATH_RE = re.compile(r"^Tengoku/EquationalTheories/.+\.lean$")
TIER_COMPAT_FORBIDDEN_RE = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|unsafe|implemented_by|extern|native_decide|"
    r"ofReduceBool|ofReduceNat|trustCompiler|opaque|macro|macro_rules|elab|elab_rules|"
    r"initialize|builtin_initialize|IO|System)\b|debug\.skipKernelTC"
)
BLOB_COMMIT_RE = re.compile(r"/blob/([0-9a-f]{40})/")
ISO_TS_RE = re.compile(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?(?:Z|[+-]\d{2}:\d{2})$")

OVERRIDE_APPROVER = "mikaelbashir14096545"
PRESERVATION_FLOOR_BPS = 9999  # 99.99% exact basis points
MIN_REASON_CHARS = 20

REQUIRED_PARITY_TOOLS = frozenset(
    {
        "frugal",
        "olean-export",
        "splitcheck",
        "gate2-vendor",
        "tolerant-build",
        "tengoku-axioms",
        "tengoku-extract",
        "tengoku-isnad",
        "tengoku-leak",
        "command-keywords",
    }
)

SEED_ALLOWED_EXACT = frozenset(
    {
        "lean-toolchain",
        "lakefile.toml",
        "lake-manifest.json",
        "Tengoku.lean",
        "Tengoku/All.lean",
        "SEED.md",
        "LICENSE-THIRD-PARTY.md",
        "NOTICE",
    }
)

PROMOTE_ALLOWED_EXACT = SEED_ALLOWED_EXACT

PROMOTE_ALLOWED_EVO_FILES = frozenset({"seed.json", "graduation.json", "upstream-updates.json", "override.json"})


INTAKE_SUBPATH_RE = re.compile(r"^(?:manifest\.jsonl|report\.json|parts/[0-9]{1,5}\.json)$")


def is_allowed_promote_path(p: str, bump_id: str, allowed_intake_libs: set[str], allowed_intake_ns: set[str]) -> bool:
    """Strict affirmative allowlist for `evolution-promote` PRs targeting `main`.

    Prevents smuggling `data/trusted/**`, `schemas/**`, `scripts/**`, `.github/**`, `tools/**`,
    `Tengoku/Native/**`, `Tengoku/Studied/**`, arbitrary non-intake `Tengoku/<Ns>` namespaces, or
    head-only intake libraries that do not exist in `base` manifests (Hacktron CMO-FD-10 & CMO-FD-12).
    `data/intake/<lib>/*` and `Tengoku/<Ns>` are accepted ONLY for libraries already present in
    `base_manifests` (new libraries must enter via normal SLSA-verified `intake` PRs).
    """
    if p in PROMOTE_ALLOWED_EXACT:
        return True
    if p == "Tengoku/Seed.lean" or p.startswith("Tengoku/Seed/"):
        return True
    if m := re.fullmatch(r"data/evolution/([^/]+)/([^/]+)", p):
        return m.group(1) == bump_id and m.group(2) in PROMOTE_ALLOWED_EVO_FILES
    if m := re.fullmatch(r"data/intake/([^/]+)/(.+)", p):
        return m.group(1) in allowed_intake_libs and bool(INTAKE_SUBPATH_RE.fullmatch(m.group(2)))
    if m := re.fullmatch(r"Tengoku/([^/]+)(?:/.*|\.lean)", p):
        ns = m.group(1)
        return ns in allowed_intake_ns and ns not in ("Native", "Studied")
    return False


def check_allowed_paths(
    cls: str,
    bump_id: str,
    files: list[tuple[str, str]],
    base_manifests: dict[str, LibraryManifest],
    head_manifests: dict[str, LibraryManifest] | None = None,
) -> list[str]:
    """Verify every changed path is inside the strict affirmative allowlist for `cls` (fail-closed)."""
    if not isinstance(base_manifests, dict):
        return [f"{cls}: base_manifests is required to enforce strict intake-namespace allowlist"]
    errs: list[str] = []
    if cls == "evolution-promote":
        if not isinstance(head_manifests, dict):
            return ["evolution-promote: head_manifests is required to enforce strict intake-namespace allowlist"]
        allowed_intake_libs = set(base_manifests)
        extra_head_libs = sorted(set(head_manifests) - allowed_intake_libs)
        for lib in extra_head_libs:
            errs.append(
                f"data/intake/{lib}/manifest.jsonl: head-only intake library {lib!r} is not in base manifests "
                "(evolution-promote upgrades existing libraries only; add new libraries via a normal intake PR)"
            )
        allowed_intake_ns = {pascal(lib) for lib in allowed_intake_libs}
        for st, p in files:
            if st == "D" and p.startswith("widget/"):
                continue
            if st == "M" and TIER_COMPAT_PATH_RE.fullmatch(p):
                continue
            if not is_allowed_promote_path(p, bump_id, allowed_intake_libs, allowed_intake_ns):
                errs.append(f"{p} (status {st}): path outside evolution-promote affirmative allowlist")
        return errs
    if cls == "evolution-seed":
        seed_path = f"data/evolution/{bump_id}/seed.json"
        base_intake_ns = {pascal(lib) for lib in base_manifests}
        for st, p in files:
            if p == seed_path:
                if st != "A":
                    errs.append(f"{p}: seed.json must be added (status {st})")
                continue
            if p in SEED_ALLOWED_EXACT or p == "Tengoku/Seed.lean" or p.startswith("Tengoku/Seed/"):
                continue
            if st == "M" and TIER_COMPAT_PATH_RE.fullmatch(p):
                continue
            if st == "D":
                if p.startswith("widget/"):
                    continue
                if m := re.fullmatch(r"data/intake/([^/]+)/.+", p):
                    if m.group(1) in base_manifests:
                        continue
                if m := re.fullmatch(r"Tengoku/([^/]+)(?:/.*|\.lean)", p):
                    ns = m.group(1)
                    if ns not in ("All", "Native", "Studied") and ns in base_intake_ns:
                        continue
            errs.append(f"{p} (status {st}): not allowed in an evolution-seed PR")
        return errs
    return [f"unknown evolution class {cls!r}"]


def _check_tier_compat_diffs(base: str, head: str, files: list[tuple[str, str]]) -> list[str]:
    """Ensure toolchain compatibility edits to existing `Tengoku/EquationalTheories/*.lean` never expose new unsafe/sorry tokens.

    Compares whole-file token counts on `lean_lex.code_only` between `base` and `head`, catching both newly
    added lines and tokens exposed by deleting/splitting block-comment delimiters (`/- ... -/`).
    """
    errs: list[str] = []
    for st, p in files:
        if st != "M" or not TIER_COMPAT_PATH_RE.fullmatch(p):
            continue
        base_raw = blob(base, p)
        head_raw = blob(head, p)
        if base_raw is None or head_raw is None:
            errs.append(f"{p}: unreadable at base or head")
            continue
        base_counts = Counter(TIER_COMPAT_FORBIDDEN_RE.findall(code_only(base_raw.decode("utf-8", errors="replace"))))
        head_counts = Counter(TIER_COMPAT_FORBIDDEN_RE.findall(code_only(head_raw.decode("utf-8", errors="replace"))))
        for tok, cnt in sorted(head_counts.items()):
            if cnt > base_counts.get(tok, 0):
                errs.append(f"{p}: forbidden token {tok!r} increased in tier compatibility edit ({base_counts.get(tok, 0)} -> {cnt})")
    return errs


OVERRIDE_LINE_RE = re.compile(r"^[ \t]*evolution-override:[ \t]*(?P<id>\S+)[ \t]*$", re.MULTILINE | re.IGNORECASE)


def _is_int(v: Any) -> bool:
    return isinstance(v, int) and not isinstance(v, bool)


def detect_evolution_class(files: list[tuple[str, str]]) -> tuple[str | None, str | None]:
    """Return `('evolution-seed' | 'evolution-promote', bump_id)` if `files` introduces an evolution marker."""
    seed_ids: set[str] = set()
    grad_ids: set[str] = set()
    for st, p in files:
        if st == "D":
            continue
        if m := re.fullmatch(r"data/evolution/([^/]+)/seed\.json", p):
            seed_ids.add(m.group(1))
        elif m := re.fullmatch(r"data/evolution/([^/]+)/graduation\.json", p):
            grad_ids.add(m.group(1))
    if len(grad_ids) == 1:
        bid = next(iter(grad_ids))
        # A real graduation PR from a seeded evolution branch carries that SAME bump's `seed.json` alongside `graduation.json`;
        # mixing a DIFFERENT bump's `seed.json` still fails closed.
        if not (seed_ids - grad_ids) and BUMP_ID_RE.fullmatch(bid):
            return "evolution-promote", bid
        return None, None
    if seed_ids and grad_ids:
        return None, None
    if len(seed_ids) == 1:
        bid = next(iter(seed_ids))
        if BUMP_ID_RE.fullmatch(bid):
            return "evolution-seed", bid
    return None, None


def is_evolution_seed(base: str, head: str) -> bool:
    if head == "--staged":
        return False
    cls, _ = detect_evolution_class(changed_files(base, head))
    return cls == "evolution-seed"


def is_evolution_promote(base: str, head: str) -> bool:
    if head == "--staged":
        return False
    cls, _ = detect_evolution_class(changed_files(base, head))
    return cls == "evolution-promote"


def _find_verified_main_sync_commit(head: str) -> tuple[str | None, str]:
    """Verify `head^{tree}` matches a recent first-parent `origin/main` commit with zero CI/gate/schema/tool drift.

    Returns `(matched_main_commit_sha, "")` on success, or `(None, reason)` on any mismatch or fetch failure (fail-closed).
    """
    head_tree = run("rev-parse", "--verify", "-q", f"{head}^{{tree}}", check=False).strip()
    if not SHA_RE.fullmatch(head_tree):
        return None, f"could not resolve git tree SHA for head {head!r}"
    has_origin = bool(run("remote", "get-url", "origin", check=False).strip())
    if not has_origin:
        return None, "no 'origin' remote: cannot verify live origin/main tree for evolution-sync"
    main_ref = "refs/remotes/origin/main"
    try:
        fetched = subprocess.run(
            ["git", "fetch", "-q", "--no-tags", "--filter=blob:none", "origin", f"+refs/heads/main:{main_ref}"],
            cwd=ROOT,
            capture_output=True,
            check=False,
            timeout=120,
        )
    except subprocess.TimeoutExpired:
        return None, "timed out fetching live origin/main to verify evolution-sync tree"
    if fetched.returncode != 0:
        return None, "failed to fetch live origin/main to verify evolution-sync tree"
    main_tip = run("rev-parse", "--verify", "-q", f"{main_ref}^{{commit}}", check=False).strip()
    if not SHA_RE.fullmatch(main_tip):
        return None, "origin/main is not resolvable"
    log_out = run("log", "--first-parent", "-n", str(SYNC_MAIN_SCAN_DEPTH), "--format=%H %T", main_tip, check=False)
    matched: str | None = None
    for line in log_out.splitlines():
        parts = line.strip().split()
        if len(parts) == 2 and SHA_RE.fullmatch(parts[0]) and parts[1] == head_tree:
            matched = parts[0]
            break
    if matched is None:
        return None, f"PR tree {head_tree[:10]} does not match any of the newest {SYNC_MAIN_SCAN_DEPTH} first-parent commits on origin/main"
    if matched != main_tip:
        drift = subprocess.run(
            ["git", "diff", "--quiet", matched, main_tip, "--", *SYNC_PROTECTED_PATHS],
            cwd=ROOT,
            capture_output=True,
            check=False,
        )
        if drift.returncode != 0:
            return (
                None,
                f"origin/main changed CI/gate/schema/tool files since {matched[:10]}; refresh evolution-sync to origin/main ({main_tip[:10]})",
            )
    return matched, ""


def _has_evolution_marker(files: list[tuple[str, str]]) -> bool:
    return any(re.fullmatch(r"data/evolution/[^/]+/(?:seed|graduation)\.json", p) for st, p in files if st != "D")


def is_evolution_sync(base: str, head: str) -> bool:
    """Return True iff targeting permanent `evolution` and `head^{tree}` matches verified live `origin/main`.

    Checked BEFORE `detect_evolution_class` because after Bump N graduates to `main`, `origin/main` carries
    Bump N's `data/evolution/<bump_id>/graduation.json` (which `evolution` did not have yet); syncing
    `evolution` to `origin/main^{tree}` before Bump N+1 therefore adds that already-merged `graduation.json`
    in `evolution..head` and MUST classify as `evolution-sync` (never as `evolution-promote`).
    """
    if head == "--staged":
        return False
    if _effective_base_ref() != "evolution":
        return False
    if not changed_files(base, head):
        return False
    matched, _ = _find_verified_main_sync_commit(head)
    return matched is not None


def check_sync(base: str, head: str, files: list[tuple[str, str]] | None = None) -> None:
    base_ref = _effective_base_ref()
    if base_ref != "evolution":
        fail(f"evolution-sync may ONLY target permanent branch 'evolution' (got base ref {base_ref!r}; NEVER main)")
    diff_files = changed_files(base, head) if files is None else files
    if not diff_files:
        fail("evolution-sync refused: empty diff")
    matched, reason = _find_verified_main_sync_commit(head)
    if matched is None:
        fail(f"evolution-sync refused: {reason}")
    head_tree = run("rev-parse", "--verify", "-q", f"{head}^{{tree}}", check=False).strip()
    print(f"evolution-sync ok: evolution tree matches origin/main commit {matched[:10]} (tree {head_tree[:10]})")


def _read_json_blob(rev: str, path: str) -> Any:
    raw = blob(rev, path)
    if raw is None:
        fail(f"missing required file {path} at {rev[:10]}")
    try:
        return json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, ValueError) as exc:
        fail(f"{path}: invalid UTF-8 JSON ({exc})")


def _read_intake_manifests(rev: str) -> dict[str, LibraryManifest]:
    """Return `{lib: LibraryManifest(statements, via, modules, toolchains, commits)}` from every `data/intake/<lib>/manifest.jsonl` at `rev`."""
    listing = run("ls-tree", "-r", "--name-only", rev, "data/intake", check=False)
    entries: list[tuple[str, str]] = []
    for raw_p in listing.splitlines():
        p = raw_p.strip()
        if m := re.fullmatch(r"data/intake/([^/]+)/manifest\.jsonl", p):
            entries.append((m.group(1), p))
    blobs = read_blobs_bytes(rev, [p for _, p in entries], roots=("data/intake",), label="evolution_check") if entries else {}
    out: dict[str, LibraryManifest] = {}
    for lib, p in entries:
        raw = blobs.get(p) or b""
        statements: dict[str, str] = {}
        via_map: dict[str, str] = {}
        mod_map: dict[str, str] = {}
        toolchains: set[str] = set()
        commits: set[str] = set()
        base_records: dict[str, tuple[str, str, str]] = {}
        for lineno, line in enumerate(raw.decode("utf-8", errors="replace").splitlines(), start=1):
            s = line.strip()
            if not s:
                continue
            try:
                rec = json.loads(s)
            except ValueError as exc:
                fail(f"{p}:{lineno} at {rev[:10]}: malformed JSON ({exc})")
            if not isinstance(rec, dict) or not isinstance(rec.get("name"), str) or not rec["name"]:
                fail(f"{p}:{lineno} at {rev[:10]}: missing valid theorem 'name'")
            stmt = rec.get("statement")
            if not isinstance(stmt, str) or not stmt.strip():
                fail(f"{p}:{lineno} at {rev[:10]}: missing valid theorem 'statement'")
            name = rec["name"]
            if name in statements and statements[name] != stmt:
                fail(f"{p}:{lineno} at {rev[:10]}: conflicting duplicate statement for {name!r}")
            statements[name] = stmt
            via_val = rec.get("via") if isinstance(rec.get("via"), str) else ""
            if via_val:
                via_map[name] = via_val
            base_stmt = rec.get("base_statement")
            if isinstance(base_stmt, str) and base_stmt.strip():
                base_name_raw = rec.get("base_name")
                bname = base_name_raw if isinstance(base_name_raw, str) and base_name_raw.strip() else name
                prev = base_records.get(bname)
                if prev is not None and prev != (name, base_stmt, via_val):
                    fail(f"{p}:{lineno} at {rev[:10]}: conflicting duplicate base_name mapping for {bname!r}")
                base_records[bname] = (name, base_stmt, via_val)
            if isinstance(rec.get("module"), str):
                mod_map[name] = rec["module"]
            if isinstance(rec.get("toolchain"), str):
                toolchains.add(rec["toolchain"])
            src_url = rec.get("source_url")
            if isinstance(src_url, str):
                cm = BLOB_COMMIT_RE.search(src_url)
                if cm:
                    commits.add(cm.group(1))
        out[lib] = LibraryManifest(statements, via_map, mod_map, toolchains, commits, base_records)
    return out


TENGOKU_PARITY_REQUIRED_FILES = (
    "TengokuAxioms.lean",
    "TengokuExtract.lean",
    "TengokuIsnad.lean",
    "TengokuLeak.lean",
    "tools/CommandKeywords.lean",
)
TENGOKU_PARITY_SPLITCHECK_PREFIX = "tools/splitcheck/"
TENGOKU_PARITY_SPLITCHECK_REQUIRED = "tools/splitcheck/olean_export/patch_lean4export.py"


def _is_parity_splitcheck_path(rel: str) -> bool:
    if not rel.startswith(TENGOKU_PARITY_SPLITCHECK_PREFIX) or rel.endswith(".pyc"):
        return False
    return not any(part in ("target", ".git", "__pycache__") for part in rel.split("/"))


def _compute_tengoku_tools_sha256(rev: str) -> str | None:
    """Compute deterministic SHA-256 of all 6 Tengoku tool inputs verified by `evolution-preflight.yml` at `rev`."""
    split_listing = [
        p.strip()
        for p in run("ls-tree", "-r", "--name-only", rev, "tools/splitcheck", check=False).splitlines()
        if _is_parity_splitcheck_path(p.strip())
    ]
    if TENGOKU_PARITY_SPLITCHECK_REQUIRED not in split_listing:
        return None
    h = hashlib.sha256()
    for rel in sorted({*TENGOKU_PARITY_REQUIRED_FILES, *split_listing}):
        raw = blob(rev, rel)
        if raw is None:
            return None
        h.update(f"{rel}\0{len(raw)}\0".encode())
        h.update(raw)
    return h.hexdigest()


def _parse_attestation_certs(raw_json: str) -> list[dict[str, Any]]:
    """Extract Sigstore OIDC certificate dicts from `gh attestation verify --format json` output (fail-closed)."""
    try:
        entries = json.loads(raw_json or "[]")
    except ValueError:
        return []
    if not isinstance(entries, list):
        return []
    certs: list[dict[str, Any]] = []
    for entry in entries:
        if not isinstance(entry, dict):
            continue
        vr = entry.get("verificationResult")
        sig = vr.get("signature") if isinstance(vr, dict) else None
        cert = sig.get("certificate") if isinstance(sig, dict) else None
        if isinstance(cert, dict):
            certs.append(cert)
    return certs


FACTORY_CRITICAL_PREFIXES = (
    "gate2/",
    "scripts/bump/",
    "scripts/frugal/",
    "scripts/evolution/",
    ".github/workflows/",
)
FACTORY_CRITICAL_EXACT = frozenset({"scripts/build-olean-export.sh"})


def _is_factory_critical_path(path: str) -> bool:
    return path in FACTORY_CRITICAL_EXACT or any(path.startswith(pfx) for pfx in FACTORY_CRITICAL_PREFIXES)


def _factory_commit_is_tool_equivalent_ancestor(
    bundle_sha: str,
    parity_sha: str,
    cache: dict[tuple[str, str], bool],
    cache_lock: threading.Lock | None = None,
) -> bool:
    """Verify `bundle_sha` equals `parity_sha` or is a `FACTORY_REPO` ancestor with zero Gate 2 / tool / workflow changes (fail-closed).

    Transient `gh api` failures (timeouts, non-zero exits, malformed JSON) are NOT cached so a single transient
    network error cannot poison subsequent bundles in the same run.
    """
    if not (SHA_RE.fullmatch(bundle_sha) and SHA_RE.fullmatch(parity_sha)):
        return False
    if bundle_sha == parity_sha:
        return True
    key = (bundle_sha, parity_sha)
    if cache_lock is not None:
        with cache_lock:
            if key in cache:
                return cache[key]
    elif key in cache:
        return cache[key]
    try:
        cmp_res = subprocess.run(
            ["gh", "api", f"repos/{FACTORY_REPO}/compare/{bundle_sha}...{parity_sha}"],
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return False
    if cmp_res.returncode != 0:
        return False
    try:
        cmp_doc = json.loads(cmp_res.stdout or "{}")
    except ValueError:
        return False

    def _store(val: bool) -> bool:
        if cache_lock is not None:
            with cache_lock:
                cache[key] = val
        else:
            cache[key] = val
        return val

    if not isinstance(cmp_doc, dict) or cmp_doc.get("status") not in ("identical", "ahead"):
        return _store(False)
    diff_files = cmp_doc.get("files")
    if not isinstance(diff_files, list) or len(diff_files) >= 300:
        return _store(False)
    for item in diff_files:
        if not isinstance(item, dict) or not isinstance(item.get("filename"), str):
            return _store(False)
        if _is_factory_critical_path(item["filename"]):
            return _store(False)
    return _store(True)


def _verify_parity_attestation_certs(raw_json: str, proof_repo: str, run_id: int, live_main_sha: str) -> bool:
    """Verify at least one Sigstore OIDC certificate cryptographically binds run ID, trigger, runner, and commit SHA."""
    expected_prefix = f"https://github.com/{proof_repo}/actions/runs/{run_id}/"
    for cert in _parse_attestation_certs(raw_json):
        if (
            cert.get("sourceRepositoryDigest") == live_main_sha
            and cert.get("buildSignerDigest") == live_main_sha
            and cert.get("runnerEnvironment") == "github-hosted"
            and cert.get("githubWorkflowTrigger") == "workflow_dispatch"
            and str(cert.get("runInvocationURI") or "").startswith(expected_prefix)
        ):
            return True
    return False


def _verify_tar_attestation(
    members: dict[str, bytes],
    canonical: bool,
    parity_factory_sha: str,
    ancestor_cache: dict[tuple[str, str], bool] | None = None,
    cache_lock: threading.Lock | None = None,
) -> bool:
    """Build canonical factory tar for `members`, verify Sigstore SLSA attestation on `main`, and prove producing factory SHA <= `parity_factory_sha`."""
    if not isinstance(parity_factory_sha, str) or not SHA_RE.fullmatch(parity_factory_sha):
        return False
    cache = ancestor_cache if ancestor_cache is not None else {}
    packed: dict[str, bytes] = {}
    for k, raw in members.items():
        if canonical and k.endswith(".lean"):
            try:
                raw = tg.canonical_text(raw.decode("utf-8")).encode("utf-8")
            except UnicodeDecodeError:
                pass
        packed[k] = raw
    with tempfile.TemporaryDirectory() as td:
        tar_path = str(Path(td) / "bundle.tar")
        write_tar(packed, tar_path)
        for wf in FACTORY_INTAKE_WORKFLOWS:
            try:
                res = subprocess.run(
                    [
                        "gh",
                        "attestation",
                        "verify",
                        tar_path,
                        "--repo",
                        FACTORY_REPO,
                        "--signer-workflow",
                        wf,
                        "--source-ref",
                        "refs/heads/main",
                        "--deny-self-hosted-runners",
                        "--format",
                        "json",
                    ],
                    capture_output=True,
                    text=True,
                    timeout=60,
                    check=False,
                )
            except subprocess.TimeoutExpired:
                continue
            if res.returncode != 0:
                continue
            expected_run_prefix = f"https://github.com/{FACTORY_REPO}/actions/runs/"
            for cert in _parse_attestation_certs(res.stdout):
                bundle_sha = str(cert.get("sourceRepositoryDigest") or "")
                signer_sha = str(cert.get("buildSignerDigest") or "")
                if (
                    SHA_RE.fullmatch(bundle_sha)
                    and signer_sha == bundle_sha
                    and cert.get("runnerEnvironment") == "github-hosted"
                    and cert.get("githubWorkflowTrigger") == "workflow_dispatch"
                    and str(cert.get("runInvocationURI") or "").startswith(expected_run_prefix)
                    and _factory_commit_is_tool_equivalent_ancestor(bundle_sha, parity_factory_sha, cache, cache_lock=cache_lock)
                ):
                    return True
    return False


def _verify_intake_slsa_provenance(
    base: str,
    head: str,
    files: list[tuple[str, str]],
    head_manifests: dict[str, LibraryManifest],
    expected_factory_sha: str,
    evo_sha: str | None = None,
    bump_id: str | None = None,
) -> list[str]:
    """Cryptographically verify EVERY modified intake library against `emissary-archangel` SLSA attestations.

    Closes Hacktron CMO-FD-13 and CMO-FD-14 without breaking multi-commit intake: every single-part and
    multi-part bundle tar must pass Sigstore SLSA verification against `competemath/emissary-archangel`
    `refs/heads/main` (`--deny-self-hosted-runners`), and the OIDC-signed `sourceRepositoryDigest` that
    produced each bundle must equal or be an ancestor of `expected_factory_sha` (`feature_parity_proof.head_sha`).
    """
    ns_to_lib = {pascal(lib): lib for lib in head_manifests}
    touched_libs: set[str] = set()
    for _, p in files:
        if m := re.fullmatch(r"data/intake/([^/]+)/.+", p):
            if m.group(1) in head_manifests:
                touched_libs.add(m.group(1))
        elif m := re.fullmatch(r"Tengoku/([^/]+)(?:/.*|\.lean)", p):
            if m.group(1) in ns_to_lib:
                touched_libs.add(ns_to_lib[m.group(1)])
    if not touched_libs:
        return []
    if not os.environ.get("GITHUB_REPOSITORY", "").strip():
        return [
            f"cannot verify SLSA provenance attestations for {len(touched_libs)} changed intake libraries without CI context (fail-closed)"
        ]
    if not isinstance(expected_factory_sha, str) or not SHA_RE.fullmatch(expected_factory_sha):
        return [f"cannot bind SLSA provenance attestations for {len(touched_libs)} changed intake libraries without valid parity head_sha"]

    canonical = os.environ.get("TENGOKU_ISNAD_REQUIRED") == "1"
    ancestor_cache: dict[tuple[str, str], bool] = {}
    cache_lock = threading.Lock()
    sorted_libs = sorted(touched_libs)

    # List `Tengoku` and `data/intake` at `head` once instead of 2*N separate `git ls-tree` calls, and batch-fetch
    # all required head blobs in one promisor-aware `cat-file --batch` so 274-library graduation runs in seconds.
    mod_listing_by_ns: dict[str, list[str]] = {}
    touched_ns = {pascal(lib) for lib in sorted_libs}
    for raw_p in run("ls-tree", "-r", "--name-only", head, "Tengoku", check=False).splitlines():
        p = raw_p.strip()
        parts = p.split("/", 2)
        if len(parts) >= 3 and parts[1] in touched_ns:
            mod_listing_by_ns.setdefault(parts[1], []).append(p)
    part_files_by_lib: dict[str, list[str]] = {}
    for raw_p in run("ls-tree", "-r", "--name-only", head, "data/intake", check=False).splitlines():
        p = raw_p.strip()
        if m := re.fullmatch(r"data/intake/([^/]+)/parts/[0-9]{1,5}\.json", p):
            if m.group(1) in touched_libs:
                part_files_by_lib.setdefault(m.group(1), []).append(p)

    all_head_paths: list[str] = []
    for lib in sorted_libs:
        ns = pascal(lib)
        all_head_paths.append(f"Tengoku/{ns}.lean")
        all_head_paths.extend(mod_listing_by_ns.get(ns, []))
        all_head_paths.append(f"data/intake/{lib}/manifest.jsonl")
        all_head_paths.append(f"data/intake/{lib}/report.json")
        all_head_paths.extend(sorted(part_files_by_lib.get(lib, [])))
    head_blobs = read_blobs_bytes(head, all_head_paths, roots=("Tengoku", "data/intake"), label="evolution_check")

    def _verify_one_lib(lib: str) -> tuple[str, list[str]]:
        lib_errs: list[str] = []
        ns = pascal(lib)
        umbrella = f"Tengoku/{ns}.lean"
        manifest_path = f"data/intake/{lib}/manifest.jsonl"
        report_path = f"data/intake/{lib}/report.json"
        mod_listing = mod_listing_by_ns.get(ns, [])
        mod_set = set(mod_listing)
        for name, mod in head_manifests[lib].modules.items():
            if f"{module_stem(mod)}.lean" not in mod_set:
                lib_errs.append(f"data/intake/{lib}/manifest.jsonl: theorem {name!r} references missing module {mod!r}")
                break
        part_files = sorted(part_files_by_lib.get(lib, []))
        if not part_files:
            # Single-part library: rebuild exact canonical tar from head's git blobs and verify SLSA attestation
            members: dict[str, bytes] = {}
            missing_blob = False
            for p in [umbrella, *mod_listing, manifest_path, report_path]:
                raw = head_blobs.get(p)
                if raw is None:
                    lib_errs.append(f"{lib}: missing required bundle file {p} at head")
                    missing_blob = True
                    break
                key = p.split("/", 3)[3] if p.startswith("data/intake/") else p
                members[key] = raw
            if missing_blob:
                return lib, lib_errs
            if not _verify_tar_attestation(
                members,
                canonical=canonical,
                parity_factory_sha=expected_factory_sha,
                ancestor_cache=ancestor_cache,
                cache_lock=cache_lock,
            ):
                lib_errs.append(
                    f"{lib}: rebuilt intake bundle failed SLSA provenance verification against {FACTORY_REPO} "
                    f"(refs/heads/main <= {expected_factory_sha[:10]}) — "
                    "Lean modules, manifest, or factory revision differ from the parity-proven Gate 2 bundle"
                )
            return lib, lib_errs

        # Multi-part library: verify each part-adding commit's canonical tar AND that head equals their exact union.
        # Prefer the protected evolution branch history (`seed_commit..evo_sha`, or `merge-base(base, evo_sha)..evo_sha`)
        # so both conflict-free single-commit overlay graduation PRs (`evolution/promote-<id>`) and `main`'s SQUASH
        # merge queue still inspect every individual attested part commit on protected `origin/evolution`.
        log_range = f"{base}..{head}"
        if evo_sha and SHA_RE.fullmatch(evo_sha):
            seed_commit = ""
            if bump_id and BUMP_ID_RE.fullmatch(bump_id):
                seed_commit = run(
                    "log",
                    "-n",
                    "1",
                    "--format=%H",
                    "--diff-filter=A",
                    evo_sha,
                    "--",
                    f"data/evolution/{bump_id}/seed.json",
                    check=False,
                ).strip()
            if SHA_RE.fullmatch(seed_commit):
                log_range = f"{seed_commit}..{evo_sha}"
            else:
                mb = run("merge-base", base, evo_sha, check=False).strip()
                if SHA_RE.fullmatch(mb):
                    log_range = f"{mb}..{evo_sha}"
        part_commits = [
            c.strip()
            for c in run(
                "log",
                "--format=%H",
                "--reverse",
                "--diff-filter=A",
                log_range,
                "--",
                report_path,
                f"data/intake/{lib}/parts",
                check=False,
            ).splitlines()
            if c.strip()
        ]
        # If a library was razed and re-intaken within the same bump, start from the latest commit that added report.json.
        report_adders = [
            c.strip()
            for c in run("log", "--format=%H", "--reverse", "--diff-filter=A", log_range, "--", report_path, check=False).splitlines()
            if c.strip()
        ]
        if len(report_adders) > 1 and report_adders[-1] in part_commits:
            part_commits = part_commits[part_commits.index(report_adders[-1]) :]
        if len(part_commits) != 1 + len(part_files):
            lib_errs.append(f"{lib}: expected {1 + len(part_files)} attested part commits, found {len(part_commits)}")
            return lib, lib_errs
        assembled: dict[str, bytes] = {}
        assembled_manifest = b""
        part_ok = True
        for idx, c in enumerate(part_commits):
            parent = run("rev-parse", "--verify", "-q", f"{c}^", check=False).strip()
            if not parent:
                lib_errs.append(f"{lib}: part commit {c[:10]} has no parent")
                part_ok = False
                break
            c_files = [
                (st, p)
                for st, p in changed_files(parent, c)
                if p == umbrella or p.startswith(f"Tengoku/{ns}/") or p.startswith(f"data/intake/{lib}/")
            ]
            c_blobs = read_blobs_bytes(c, [p for _, p in c_files], roots=("Tengoku", "data/intake"), label="evolution_check")
            members = {}
            for _, p in c_files:
                raw = c_blobs.get(p)
                if raw is None:
                    part_ok = False
                    break
                if idx > 0 and p == manifest_path:
                    prev_m = blob(parent, manifest_path) or b""
                    if not raw.startswith(prev_m):
                        lib_errs.append(f"{lib}: part {idx + 1} commit {c[:10]} modified earlier manifest lines")
                        part_ok = False
                        break
                    members["manifest.jsonl"] = raw[len(prev_m) :]
                    assembled_manifest += raw[len(prev_m) :]
                elif p == manifest_path:
                    members["manifest.jsonl"] = raw
                    assembled_manifest = raw
                elif idx > 0 and p.startswith(f"data/intake/{lib}/parts/"):
                    members["report.json"] = raw
                    assembled[p] = raw
                elif p == report_path:
                    members["report.json"] = raw
                    assembled[p] = raw
                else:
                    members[p] = raw
                    assembled[p] = raw
            if not part_ok or not _verify_tar_attestation(
                members,
                canonical=canonical,
                parity_factory_sha=expected_factory_sha,
                ancestor_cache=ancestor_cache,
                cache_lock=cache_lock,
            ):
                lib_errs.append(
                    f"{lib}: part {idx + 1} ({c[:10]}) failed SLSA provenance verification against {FACTORY_REPO} "
                    f"(refs/heads/main <= {expected_factory_sha[:10]})"
                )
                part_ok = False
                break
        if part_ok:
            assembled[manifest_path] = assembled_manifest
            head_paths = {umbrella, *mod_listing, manifest_path, report_path, *part_files}
            if set(assembled) != head_paths or any(assembled[p] != head_blobs.get(p) for p in head_paths):
                lib_errs.append(f"{lib}: head files differ from attested part union (unattested post-intake modification detected)")
        return lib, lib_errs

    errs: list[str] = []
    if len(sorted_libs) <= 1:
        for lib in sorted_libs:
            _, lib_errs = _verify_one_lib(lib)
            errs.extend(lib_errs)
    else:
        with ThreadPoolExecutor(max_workers=min(4, len(sorted_libs))) as pool:
            per_lib = dict(pool.map(_verify_one_lib, sorted_libs))
        for lib in sorted_libs:
            errs.extend(per_lib.get(lib, []))
    return errs


def _verify_intake_reports(rev: str, head_manifests: dict[str, LibraryManifest]) -> list[str]:
    """Verify every head intake library report has `gate2_unjudged == []` and a valid `bundle_sha256`."""
    errs: list[str] = []
    listing = run("ls-tree", "-r", "--name-only", rev, "data/intake", check=False)
    report_paths: dict[str, list[str]] = {}
    for p in listing.splitlines():
        p = p.strip()
        if m := re.fullmatch(r"data/intake/([^/]+)/(?:report\.json|parts/[0-9]{1,5}\.json)", p):
            report_paths.setdefault(m.group(1), []).append(p)
    all_report_paths = [
        rp
        for lib in sorted(head_manifests)
        if f"data/intake/{lib}/report.json" in report_paths.get(lib, [])
        for rp in sorted(report_paths.get(lib, []))
    ]
    report_blobs = read_blobs_bytes(rev, all_report_paths, roots=("data/intake",), label="evolution_check") if all_report_paths else {}
    for lib in sorted(head_manifests):
        paths = report_paths.get(lib, [])
        if f"data/intake/{lib}/report.json" not in paths:
            errs.append(f"data/intake/{lib}/report.json: missing Gate 2 provenance report")
            continue
        for rp in sorted(paths):
            raw = report_blobs.get(rp)
            if raw is None:
                errs.append(f"{rp}: unreadable report blob")
                continue
            try:
                doc = json.loads(raw.decode("utf-8"))
            except (UnicodeDecodeError, ValueError) as exc:
                errs.append(f"{rp}: invalid JSON ({exc})")
                continue
            if not isinstance(doc, dict):
                errs.append(f"{rp}: report must be a JSON object")
                continue
            if doc.get("gate2_unjudged") != []:
                errs.append(f"{rp}: gate2_unjudged must be [] (got {doc.get('gate2_unjudged')!r})")
            bsha = doc.get("bundle_sha256")
            if not isinstance(bsha, str) or not SHA256_RE.fullmatch(bsha):
                errs.append(f"{rp}: missing valid 64-char hex bundle_sha256")
    return errs


def _verify_evolution_branch_binding(
    head: str,
    bump_id: str,
    ic_commit: str,
    tengoku_tree_sha: str,
    data_intake_tree_sha: str,
    evo_branch: str | None = None,
) -> list[str]:
    """Bind an `evolution-promote` PR strictly to the live protected `origin/evolution` (or `origin/evolution/<bump_id>`) branch tip.

    Closes Hacktron CMO-FD-13: all upgraded `Tengoku/<Lib>` modules and `data/intake/<lib>` files MUST
    have landed on protected `evolution` (or `evolution/<bump_id>`) through `intake_check.py` (SLSA-attested factory
    bundles + Gate 2 kernel statement entailment). Always refreshes the protected branch live from origin
    and fails closed on missing remote, failed fetch, missing trees/files, or invalid/non-ancestor commit.
    """
    evo_branch = evo_branch or f"evolution/{bump_id}"
    if not is_valid_evolution_branch(evo_branch, bump_id):
        return [f"invalid evolution branch {evo_branch!r} for bump {bump_id!r}"]
    has_origin = bool(run("remote", "get-url", "origin", check=False).strip())
    if not has_origin:
        return [f"no 'origin' remote: cannot verify protected branch {evo_branch!r}"]
    evo_ref = f"refs/remotes/origin/{evo_branch}"
    fetched = subprocess.run(
        ["git", "fetch", "-q", "--no-tags", "--filter=blob:none", "origin", f"+refs/heads/{evo_branch}:{evo_ref}"],
        cwd=ROOT,
        capture_output=True,
        check=False,
    )
    if fetched.returncode != 0:
        return [f"failed to fetch protected branch {evo_branch!r} from origin (cannot verify graduation provenance)"]
    evo_sha = run("rev-parse", "--verify", "-q", f"{evo_ref}^{{commit}}", check=False).strip()
    if not SHA_RE.fullmatch(evo_sha):
        return [f"protected branch {evo_branch!r} is not resolvable (cannot verify graduation provenance)"]

    errs: list[str] = []
    evo_tg_tree = run("rev-parse", "--verify", "-q", f"{evo_sha}:Tengoku", check=False).strip()
    if not SHA_RE.fullmatch(evo_tg_tree) or evo_tg_tree != tengoku_tree_sha:
        errs.append(f"PR Tengoku tree differs from protected branch {evo_branch!r} (graduate exact branch tree only)")
    evo_in_tree = run("rev-parse", "--verify", "-q", f"{evo_sha}:data/intake", check=False).strip()
    if not SHA_RE.fullmatch(evo_in_tree) or evo_in_tree != data_intake_tree_sha:
        errs.append(f"PR data/intake tree differs from protected branch {evo_branch!r} (cannot edit intake bundles in promote PR)")
    head_records_tree = run("rev-parse", "--verify", "-q", f"{head}:data/trusted", check=False).strip()
    evo_records_tree = run("rev-parse", "--verify", "-q", f"{evo_sha}:data/trusted", check=False).strip()
    if not SHA_RE.fullmatch(evo_records_tree) or evo_records_tree != head_records_tree:
        errs.append(f"PR data/trusted tree differs from protected branch {evo_branch!r}")
    for rel in REQUIRED_BOUND_FILES:
        evo_blob = blob(evo_sha, rel)
        if evo_blob is None or evo_blob != blob(head, rel):
            errs.append(f"PR {rel} differs from protected branch {evo_branch!r}")
    for rel in OPTIONAL_BOUND_FILES:
        if blob(evo_sha, rel) != blob(head, rel):
            errs.append(f"PR {rel} differs from protected branch {evo_branch!r}")
    if not SHA_RE.fullmatch(ic_commit):
        errs.append("independent_check commit is not a valid SHA (cannot bind to protected branch)")
    else:
        anc = subprocess.run(["git", "merge-base", "--is-ancestor", ic_commit, evo_sha], cwd=ROOT, capture_output=True, check=False)
        if anc.returncode != 0:
            errs.append(f"independent_check commit {ic_commit[:10]} is not an ancestor of protected branch {evo_branch!r}")
    return errs


def _read_sources_commits(rev: str) -> dict[str, str]:
    raw = blob(rev, "schemas/sources.json")
    if not raw:
        return {}
    try:
        doc = json.loads(raw.decode("utf-8"))
    except ValueError:
        return {}
    corpora = doc.get("corpora") if isinstance(doc, dict) else None
    if not isinstance(corpora, dict):
        return {}
    return {
        k: str(v["commit"]) for k, v in corpora.items() if isinstance(k, str) and isinstance(v, dict) and isinstance(v.get("commit"), str)
    }


def _validate_parity_proof(proof: Any, target_toolchain: str, ctx: str) -> list[str]:
    if not isinstance(proof, dict):
        return [f"{ctx}: must be a JSON object"]
    errs: list[str] = []
    if proof.get("repo") != "competemath/emissary-archangel":
        errs.append(f"{ctx}.repo: must be 'competemath/emissary-archangel'")
    if not _is_int(proof.get("run_id")) or proof["run_id"] <= 0:
        errs.append(f"{ctx}.run_id: must be positive integer workflow run id")
    if not isinstance(proof.get("head_sha"), str) or not SHA_RE.fullmatch(proof["head_sha"]):
        errs.append(f"{ctx}.head_sha: must be 40-char lowercase hex emissary-archangel commit SHA")
    if not isinstance(proof.get("tengoku_commit"), str) or not SHA_RE.fullmatch(proof["tengoku_commit"]):
        errs.append(f"{ctx}.tengoku_commit: must be 40-char lowercase hex tengoku commit SHA")
    if not isinstance(proof.get("tengoku_tools_sha256"), str) or not SHA256_RE.fullmatch(proof["tengoku_tools_sha256"]):
        errs.append(f"{ctx}.tengoku_tools_sha256: must be 64-char lowercase hex digest of Tengoku tool sources")
    if not isinstance(proof.get("sha256"), str) or not SHA256_RE.fullmatch(proof["sha256"]):
        errs.append(f"{ctx}.sha256: must be 64-char lowercase hex digest")
    if proof.get("toolchain") != target_toolchain:
        errs.append(f"{ctx}.toolchain: {proof.get('toolchain')!r} != {target_toolchain!r}")
    tools = proof.get("tools_verified")
    if not isinstance(tools, list) or not all(isinstance(t, str) for t in tools):
        errs.append(f"{ctx}.tools_verified: must be a list of verified tool names")
    else:
        missing = sorted(REQUIRED_PARITY_TOOLS - set(tools))
        if missing:
            errs.append(f"{ctx}.tools_verified: missing mandatory feature-parity proofs for {missing}")
    return errs


def _parse_iso_dt(raw: Any) -> datetime | None:
    if not isinstance(raw, str) or not ISO_TS_RE.fullmatch(raw.strip()):
        return None
    try:
        return datetime.fromisoformat(raw.strip().replace("Z", "+00:00"))
    except ValueError:
        return None


def _verify_parity_commit_binding(
    proof: dict[str, Any],
    doc: dict[str, Any],
    base: str,
    head: str,
    expected_tengoku_commit: str,
    run_head_sha: str,
    run_created_dt: datetime | None,
    run_created_raw: Any,
    run_id: int,
    ctx: str,
) -> list[str]:
    """Bind parity proof strictly to the exact factory commit, reviewed Tengoku commit, Tengoku tool sources, and commit timestamps."""
    errs: list[str] = []
    if proof["head_sha"] != run_head_sha:
        errs.append(f"{ctx}: claimed head_sha {proof['head_sha'][:10]!r} != run head_sha {run_head_sha[:10]!r}")
    if doc.get("emissary_commit") != run_head_sha:
        errs.append(f"{ctx}: artifact emissary_commit {doc.get('emissary_commit')!r} != run head_sha {run_head_sha!r}")

    if not SHA_RE.fullmatch(expected_tengoku_commit):
        errs.append(f"{ctx}: expected tengoku commit is invalid ({expected_tengoku_commit!r})")
    else:
        if proof["tengoku_commit"] != expected_tengoku_commit:
            errs.append(f"{ctx}: claimed tengoku_commit {proof['tengoku_commit'][:10]!r} != expected {expected_tengoku_commit[:10]!r}")
        if doc.get("tengoku_commit") != expected_tengoku_commit:
            errs.append(f"{ctx}: artifact tengoku_commit {doc.get('tengoku_commit')!r} != expected {expected_tengoku_commit!r}")

    head_tools_sha = _compute_tengoku_tools_sha256(head)
    if head_tools_sha is None:
        errs.append(f"{ctx}: could not compute Tengoku tool sources digest at head {head[:10]}")
    else:
        if proof["tengoku_tools_sha256"] != head_tools_sha:
            errs.append(f"{ctx}: claimed tengoku_tools_sha256 does not match head Tengoku tool sources")
        if doc.get("tengoku_tools_sha256") != head_tools_sha:
            errs.append(f"{ctx}: artifact tengoku_tools_sha256 does not match head Tengoku tool sources")
        if SHA_RE.fullmatch(expected_tengoku_commit) and expected_tengoku_commit != head:
            target_tools_sha = _compute_tengoku_tools_sha256(expected_tengoku_commit)
            if target_tools_sha != head_tools_sha:
                errs.append(f"{ctx}: Tengoku tool sources at {expected_tengoku_commit[:10]} differ from head {head[:10]}")

    if run_created_dt is None:
        errs.append(f"{ctx}: run {run_id} missing or invalid created_at timestamp")
        return errs

    for label, ref in (("base", base), ("reviewed evolution", expected_tengoku_commit)):
        if not SHA_RE.fullmatch(ref):
            continue
        if label == "reviewed evolution" and ref == base:
            continue
        commit_iso = run("show", "-s", "--format=%cI", ref, check=False).strip()
        commit_dt = _parse_iso_dt(commit_iso)
        if commit_dt is None:
            errs.append(f"{ctx}: could not resolve commit timestamp for {label} commit {ref[:10]}")
        elif run_created_dt < commit_dt:
            errs.append(f"{ctx}: run {run_id} created_at ({run_created_raw}) predates {label} commit ({commit_iso})")
    return errs


def _fetch_verified_parity_proof(
    proof: dict[str, Any],
    base: str,
    head: str,
    expected_tengoku_commit: str,
    bump_id: str,
    target_toolchain: str,
    ctx: str,
) -> list[str]:
    """Independently verify `feature_parity_proof` against a live `main` run, factory & Tengoku commits, tool digest, and SLSA attestation (fail-closed).

    Closes Hacktron CMO-FD-14 at the cryptographic root:
      1. Binds `run_meta["head_sha"] == proof["head_sha"] == doc["emissary_commit"] == live_main_sha`.
      2. Verifies Sigstore SLSA build-provenance with `--source-digest`, `--signer-digest`, and `--deny-self-hosted-runners`.
      3. Binds `proof["tengoku_commit"] == doc["tengoku_commit"] == expected_tengoku_commit` (`base` on seed, `ic_commit` on promote)
         and `proof["tengoku_tools_sha256"] == doc["tengoku_tools_sha256"] == _compute_tengoku_tools_sha256(head)`.
      4. Rejects runs created before `base` or `expected_tengoku_commit`, requires exact `display_title`, and hashes raw artifact bytes.
    """
    errs: list[str] = []
    run_id = proof["run_id"]
    expected_sha = proof["sha256"]
    proof_repo = proof["repo"]

    if not os.environ.get("GITHUB_REPOSITORY", "").strip():
        return [f"{ctx}: cannot verify feature_parity_proof workflow run/artifact without CI context (fail-closed)"]
    try:
        r_run = subprocess.run(
            ["gh", "api", f"repos/{proof_repo}/actions/runs/{run_id}"],
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return [f"{ctx}: timed out fetching run {run_id} from {proof_repo}"]
    if r_run.returncode != 0:
        return [f"{ctx}: could not fetch run {run_id} from {proof_repo}: {r_run.stderr.strip()[:160]}"]
    try:
        run_meta = json.loads(r_run.stdout or "{}")
    except ValueError as exc:
        return [f"{ctx}: malformed run metadata for {run_id} ({exc})"]
    if not isinstance(run_meta, dict):
        return [f"{ctx}: run metadata for {run_id} is not a JSON object"]

    try:
        r_ref = subprocess.run(
            ["gh", "api", f"repos/{proof_repo}/git/ref/heads/main"],
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return [f"{ctx}: timed out fetching live main ref for {proof_repo}"]
    if r_ref.returncode != 0:
        return [f"{ctx}: could not fetch live main ref for {proof_repo}: {r_ref.stderr.strip()[:160]}"]
    try:
        ref_meta = json.loads(r_ref.stdout or "{}")
    except ValueError as exc:
        return [f"{ctx}: malformed live main ref metadata for {proof_repo} ({exc})"]
    live_main_sha = str((ref_meta.get("object") or {}).get("sha") or "") if isinstance(ref_meta, dict) else ""
    if not SHA_RE.fullmatch(live_main_sha):
        return [f"{ctx}: live main ref for {proof_repo} has invalid SHA {live_main_sha!r}"]

    with tempfile.TemporaryDirectory() as td:
        try:
            dl = subprocess.run(
                ["gh", "run", "download", str(run_id), "-R", proof_repo, "-n", f"feature-parity-{bump_id}", "-D", td],
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
        except subprocess.TimeoutExpired:
            return [f"{ctx}: timed out downloading feature-parity-{bump_id} artifact on run {run_id}"]
        p_file = Path(td) / f"feature-parity-{bump_id}.json"
        if dl.returncode != 0 or not p_file.is_file():
            return [f"{ctx}: missing feature-parity-{bump_id} artifact on run {run_id}"]
        try:
            att = subprocess.run(
                [
                    "gh",
                    "attestation",
                    "verify",
                    str(p_file),
                    "--repo",
                    proof_repo,
                    "--signer-workflow",
                    f"{proof_repo}/.github/workflows/evolution-preflight.yml",
                    "--source-ref",
                    "refs/heads/main",
                    "--source-digest",
                    live_main_sha,
                    "--signer-digest",
                    live_main_sha,
                    "--deny-self-hosted-runners",
                    "--format",
                    "json",
                ],
                capture_output=True,
                text=True,
                timeout=60,
                check=False,
            )
        except subprocess.TimeoutExpired:
            errs.append(f"{ctx}: timed out verifying SLSA provenance for feature-parity artifact")
        else:
            if att.returncode != 0 or not _verify_parity_attestation_certs(att.stdout, proof_repo, run_id, live_main_sha):
                errs.append(
                    f"{ctx}: feature-parity artifact failed SLSA provenance verification against {proof_repo} "
                    f"(refs/heads/main @ {live_main_sha[:10]}, run {run_id})"
                )
        raw_bytes = p_file.read_bytes()

    if run_meta.get("id") != run_id:
        errs.append(f"{ctx}: run metadata id {run_meta.get('id')!r} != {run_id}")
    if run_meta.get("status") != "completed":
        errs.append(f"{ctx}: run {run_id} status is {run_meta.get('status')!r}, not 'completed'")
    if run_meta.get("conclusion") != "success":
        errs.append(f"{ctx}: run {run_id} conclusion is {run_meta.get('conclusion')!r}, not 'success'")
    if run_meta.get("event") != "workflow_dispatch":
        errs.append(f"{ctx}: run {run_id} event is {run_meta.get('event')!r}, not 'workflow_dispatch'")
    if run_meta.get("head_branch") != "main":
        errs.append(f"{ctx}: run {run_id} head_branch is {run_meta.get('head_branch')!r}, must be 'main'")
    head_repo = str((run_meta.get("head_repository") or {}).get("full_name") or "").lower()
    if head_repo != proof_repo.lower():
        errs.append(f"{ctx}: run {run_id} head_repository is {head_repo!r}, must be {proof_repo.lower()!r}")
    run_head_sha = str(run_meta.get("head_sha") or "")
    if not SHA_RE.fullmatch(run_head_sha) or run_head_sha != live_main_sha:
        errs.append(f"{ctx}: run {run_id} head_sha {run_head_sha[:10]!r} != live {proof_repo} main {live_main_sha[:10]!r}")
    if run_meta.get("path") != ".github/workflows/evolution-preflight.yml":
        errs.append(f"{ctx}: run {run_id} workflow path is {run_meta.get('path')!r}, not evolution-preflight.yml")
    expected_title = f"evolution-preflight {bump_id} ({target_toolchain})"
    if run_meta.get("display_title") != expected_title:
        errs.append(f"{ctx}: run {run_id} title {run_meta.get('display_title')!r} != {expected_title!r}")
    actual_sha = hashlib.sha256(raw_bytes).hexdigest()
    try:
        doc = json.loads(raw_bytes.decode("utf-8"))
    except (UnicodeDecodeError, ValueError) as exc:
        return errs + [f"{ctx}: artifact JSON unreadable ({exc})"]
    if not isinstance(doc, dict):
        return errs + [f"{ctx}: artifact root must be a JSON object"]
    # Strictly verify raw artifact bytes SHA-256 (never trust a self-declared digest field inside the JSON)
    if actual_sha != expected_sha:
        errs.append(f"{ctx}: sha256 mismatch (claimed {expected_sha[:12]}, artifact {actual_sha[:12]})")
    if doc.get("run_id") != run_id:
        errs.append(f"{ctx}: artifact run_id {doc.get('run_id')!r} != {run_id}")
    if doc.get("bump_id") != bump_id:
        errs.append(f"{ctx}: artifact bump_id {doc.get('bump_id')!r} != {bump_id!r}")
    if doc.get("toolchain") != target_toolchain:
        errs.append(f"{ctx}: artifact toolchain {doc.get('toolchain')!r} != {target_toolchain!r}")
    if doc.get("all_passed") is not True:
        errs.append(f"{ctx}: artifact all_passed is not true")
    art_tools = doc.get("tools_verified")
    if not isinstance(art_tools, list) or not all(isinstance(t, str) for t in art_tools) or (REQUIRED_PARITY_TOOLS - set(art_tools)):
        errs.append(f"{ctx}: artifact missing required tools or malformed tools_verified")
    errs.extend(
        _verify_parity_commit_binding(
            proof,
            doc,
            base,
            head,
            expected_tengoku_commit,
            run_head_sha,
            _parse_iso_dt(run_meta.get("created_at")),
            run_meta.get("created_at"),
            run_id,
            ctx,
        )
    )
    return errs


REQUIRED_BOUND_FILES = (
    "lean-toolchain",
    "lakefile.toml",
    "lake-manifest.json",
    "Tengoku.lean",
)
OPTIONAL_BOUND_FILES = ("lakefile.lean",)
INDEPENDENT_CHECK_BOUND_FILES = REQUIRED_BOUND_FILES + OPTIONAL_BOUND_FILES


def _verify_independent_check(
    ic: Any,
    head: str,
    target_toolchain: str,
    tengoku_tree_sha: str,
    data_intake_tree_sha: str,
    ctx: str,
) -> list[str]:
    """Independently verify `independent_check` against an actual `main`-workflow run & artifact (fail-closed).

    Closes the metadata-forgery gap (Hacktron CMO-FD-11): `graduation.json` cannot self-attest PASS;
    there are no env-var bypass hooks. The gate fetches the real `independent-check.yml` run from `main`,
    hashes the downloaded `independent-check.json` raw artifact bytes against `report_sha256`, verifies
    nanoda + axiom_scan + trusted_records + shards inside the report, and verifies that the checked commit's
    `Tengoku/`, `data/intake/`, `data/trusted/`, and build-root files match `head` identically.
    """
    if not isinstance(ic, dict):
        return [f"{ctx}: must be a JSON object"]
    errs: list[str] = []
    if ic.get("mode") not in ("splitcheck", "independent-check"):
        errs.append(f"{ctx}.mode: must be 'splitcheck' or 'independent-check'")
    if ic.get("verdict") != "PASS":
        errs.append(f"{ctx}.verdict: must be 'PASS'")
    if ic.get("sorry_axioms") != 0 or isinstance(ic.get("sorry_axioms"), bool):
        errs.append(f"{ctx}.sorry_axioms: must be 0")
    if ic.get("non_standard_axioms") != 0 or isinstance(ic.get("non_standard_axioms"), bool):
        errs.append(f"{ctx}.non_standard_axioms: must be 0")
    if ic.get("all_theorems") is not True:
        errs.append(f"{ctx}.all_theorems: must be true")
    if not isinstance(ic.get("report_sha256"), str) or not SHA256_RE.fullmatch(ic["report_sha256"]):
        errs.append(f"{ctx}.report_sha256: must be 64-char lowercase hex SHA-256")
    if not _is_int(ic.get("run_id")) or ic["run_id"] <= 0:
        errs.append(f"{ctx}.run_id: must be positive integer independent-check workflow run id")
    ic_commit = ic.get("commit")
    if not isinstance(ic_commit, str) or not SHA_RE.fullmatch(ic_commit):
        errs.append(f"{ctx}.commit: must be 40-char lowercase hex commit SHA verified by independent-check")
    if errs:
        return errs

    run_id = ic["run_id"]
    expected_sha = ic["report_sha256"]

    repo = os.environ.get("GITHUB_REPOSITORY", "").strip()
    if not repo:
        return [f"{ctx}: cannot verify independent_check workflow run/artifact without CI context (fail-closed)"]
    r_run = subprocess.run(
        ["gh", "api", f"repos/{repo}/actions/runs/{run_id}"],
        capture_output=True,
        text=True,
        check=False,
    )
    if r_run.returncode != 0:
        return [f"{ctx}: could not fetch independent-check run {run_id} from {repo}: {r_run.stderr.strip()[:160]}"]
    try:
        run_meta = json.loads(r_run.stdout or "{}")
    except ValueError as exc:
        return [f"{ctx}: malformed run metadata for {run_id} ({exc})"]
    if not isinstance(run_meta, dict):
        return [f"{ctx}: run metadata for {run_id} is not a JSON object"]
    with tempfile.TemporaryDirectory() as td:
        dl = subprocess.run(
            ["gh", "run", "download", str(run_id), "-R", repo, "-n", "independent-check", "-D", td],
            capture_output=True,
            text=True,
            check=False,
        )
        r_file = Path(td) / "independent-check.json"
        if dl.returncode != 0 or not r_file.is_file():
            return [f"{ctx}: missing independent-check artifact on run {run_id}"]
        raw_bytes = r_file.read_bytes()

    if run_meta.get("id") != run_id:
        errs.append(f"{ctx}: run metadata id {run_meta.get('id')!r} != {run_id}")
    if run_meta.get("status") != "completed":
        errs.append(f"{ctx}: run {run_id} status is {run_meta.get('status')!r}, not 'completed'")
    if run_meta.get("conclusion") != "success":
        errs.append(f"{ctx}: run {run_id} conclusion is {run_meta.get('conclusion')!r}, not 'success'")
    if run_meta.get("event") not in ("workflow_dispatch", "schedule"):
        errs.append(f"{ctx}: run {run_id} event is {run_meta.get('event')!r}, must be workflow_dispatch or schedule")
    if run_meta.get("head_branch") != "main":
        errs.append(f"{ctx}: run {run_id} head_branch is {run_meta.get('head_branch')!r}, must be 'main'")
    head_repo = str((run_meta.get("head_repository") or {}).get("full_name") or "").lower()
    if head_repo != repo.lower():
        errs.append(f"{ctx}: run {run_id} head_repository is {head_repo!r}, must be {repo.lower()!r}")
    if run_meta.get("path") != ".github/workflows/independent-check.yml":
        errs.append(f"{ctx}: run {run_id} workflow path is {run_meta.get('path')!r}, not independent-check.yml")
    if run_meta.get("display_title") != f"independent check of {ic_commit}":
        errs.append(f"{ctx}: run {run_id} title {run_meta.get('display_title')!r} != 'independent check of {ic_commit}'")

    actual_sha = hashlib.sha256(raw_bytes).hexdigest()
    if actual_sha != expected_sha:
        errs.append(f"{ctx}: report_sha256 mismatch (claimed {expected_sha[:12]}, actual artifact {actual_sha[:12]})")
    try:
        rep = json.loads(raw_bytes.decode("utf-8"))
    except (UnicodeDecodeError, ValueError) as exc:
        return errs + [f"{ctx}: independent-check.json unreadable ({exc})"]
    if not isinstance(rep, dict):
        return errs + [f"{ctx}: independent-check.json must be a JSON object"]
    if rep.get("commit") != ic_commit:
        errs.append(f"{ctx}: report commit {rep.get('commit')!r} != {ic_commit!r}")
    if rep.get("toolchain") != target_toolchain:
        errs.append(f"{ctx}: report toolchain {rep.get('toolchain')!r} != {target_toolchain!r}")
    expected_run_url = f"https://github.com/{repo}/actions/runs/{run_id}"
    if rep.get("run") != expected_run_url:
        errs.append(f"{ctx}: report run URL {rep.get('run')!r} != {expected_run_url!r}")

    checker_key = str(rep.get("checker") or ("warrant" if isinstance(rep.get("warrant"), dict) and "nanoda" not in rep else "nanoda"))
    if checker_key not in ("nanoda", "warrant"):
        errs.append(f"{ctx}: report checker {checker_key!r} must be 'nanoda' or 'warrant'")
        checker_block = None
    else:
        checker_block = rep.get(checker_key)
    if not isinstance(checker_block, dict):
        errs.append(f"{ctx}: report missing {checker_key} object")
    else:
        if checker_block.get("errors") != 0 or isinstance(checker_block.get("errors"), bool):
            errs.append(f"{ctx}: report {checker_key}.errors is {checker_block.get('errors')!r}, must be 0")
        if not _is_int(checker_block.get("declarations_checked")) or checker_block["declarations_checked"] <= 0:
            errs.append(f"{ctx}: report {checker_key}.declarations_checked must be > 0")

    shards = rep.get("shards")
    if not isinstance(shards, list) or not shards:
        errs.append(f"{ctx}: report shards must be a non-empty list")

    ax = rep.get("axiom_scan")
    if not isinstance(ax, dict) or ax.get("passed") is not True:
        errs.append(f"{ctx}: report axiom_scan.passed is not true")
    else:
        if ax.get("failures") != []:
            errs.append(f"{ctx}: report axiom_scan.failures is non-empty or missing")
        if ("sorry" in ax and (ax["sorry"] != 0 or isinstance(ax["sorry"], bool))) or (
            "non_standard" in ax and (ax["non_standard"] != 0 or isinstance(ax["non_standard"], bool))
        ):
            errs.append(f"{ctx}: report axiom_scan recorded sorry={ax.get('sorry')} non_standard={ax.get('non_standard')}")
        resting = ax.get("resting_on_other_axioms")
        if not isinstance(resting, dict) or resting.get("sorryAx"):
            errs.append(f"{ctx}: report axiom_scan.resting_on_other_axioms missing or has sorryAx users")
        tr = ax.get("trusted_records")
        if not isinstance(tr, dict):
            errs.append(f"{ctx}: report axiom_scan.trusted_records missing")
        else:
            for k in ("resting_on_more", "missing_from_compiled_libraries", "intake_not_under_manifest_name"):
                if tr.get(k) != []:
                    errs.append(f"{ctx}: report axiom_scan.trusted_records.{k} must be []")

    # Verify the checked commit exists and matches head identically on all code, intake, trusted, and build-root inputs
    if not run("rev-parse", "--verify", "-q", f"{ic_commit}^{{commit}}", check=False).strip():
        run("fetch", "-q", "--no-tags", "--filter=blob:none", "origin", ic_commit, check=False)
    if not run("rev-parse", "--verify", "-q", f"{ic_commit}^{{commit}}", check=False).strip():
        return errs + [f"{ctx}: checked commit {ic_commit} is not resolvable in git"]
    checked_tg_tree = run("rev-parse", "--verify", "-q", f"{ic_commit}:Tengoku", check=False).strip()
    checked_in_tree = run("rev-parse", "--verify", "-q", f"{ic_commit}:data/intake", check=False).strip()
    if checked_tg_tree != tengoku_tree_sha:
        errs.append(f"{ctx}: checked commit Tengoku tree ({checked_tg_tree[:10]}) != PR Tengoku tree ({tengoku_tree_sha[:10]})")
    if checked_in_tree != data_intake_tree_sha:
        errs.append(f"{ctx}: checked commit data/intake tree ({checked_in_tree[:10]}) != PR data/intake tree ({data_intake_tree_sha[:10]})")
    head_records_tree = run("rev-parse", "--verify", "-q", f"{head}:data/trusted", check=False).strip()
    checked_records_tree = run("rev-parse", "--verify", "-q", f"{ic_commit}:data/trusted", check=False).strip()
    if not SHA_RE.fullmatch(checked_records_tree) or checked_records_tree != head_records_tree:
        errs.append(f"{ctx}: checked commit data/trusted tree differs from PR head")
    checked_tc = (blob(ic_commit, "lean-toolchain") or b"").decode("utf-8", errors="replace").strip()
    if checked_tc != target_toolchain:
        errs.append(f"{ctx}: checked commit lean-toolchain ({checked_tc!r}) != {target_toolchain!r}")
    for rel in REQUIRED_BOUND_FILES:
        ic_blob = blob(ic_commit, rel)
        if ic_blob is None or ic_blob != blob(head, rel):
            errs.append(f"{ctx}: checked commit {rel} differs from PR head")
    for rel in OPTIONAL_BOUND_FILES:
        if blob(ic_commit, rel) != blob(head, rel):
            errs.append(f"{ctx}: checked commit {rel} differs from PR head")
    return errs


def verify_override_review(reviews: list[dict[str, Any]], approver: str, head_sha: str, bump_id: str) -> tuple[bool, str]:
    """Verify an active APPROVED review by `approver` on `head_sha` naming `evolution-override: <bump_id>`.

    Fails closed on malformed/missing `submitted_at` or `id` metadata for any state-changing review by
    `approver`, and fails closed if `approver`'s latest state-changing review (globally or on `head_sha`)
    is not `APPROVED`.
    """
    approver_lower = approver.lower()
    approver_state_reviews: list[tuple[str, int, int, dict[str, Any]]] = []
    for idx, r in enumerate(reviews):
        if not isinstance(r, dict):
            return False, "malformed review entry (expected object)"
        who = str((r.get("user") or {}).get("login") or "").lower()
        state = str(r.get("state") or "")
        if who != approver_lower or state not in ("APPROVED", "CHANGES_REQUESTED", "DISMISSED"):
            continue
        ts = r.get("submitted_at")
        if not isinstance(ts, str) or not ISO_TS_RE.fullmatch(ts):
            return False, f"state-changing review by {approver} has missing or invalid submitted_at timestamp ({ts!r})"
        rid = r.get("id", 0)
        if rid is None:
            rid = 0
        if not _is_int(rid) or rid < 0:
            return False, f"state-changing review by {approver} has invalid review id ({rid!r})"
        approver_state_reviews.append((ts, rid, idx, r))

    approver_state_reviews.sort(key=lambda t: (t[0], t[1], t[2]), reverse=True)
    if approver_state_reviews:
        latest_state = str(approver_state_reviews[0][3].get("state") or "")
        if latest_state != "APPROVED":
            return False, f"latest review by {approver} has state {latest_state!r}, not APPROVED (override invalidated)"
        head_reviews = [item for item in approver_state_reviews if str(item[3].get("commit_id") or "") == head_sha]
        if head_reviews and str(head_reviews[0][3].get("state") or "") != "APPROVED":
            return False, f"latest review on {head_sha[:8]} by {approver} is not APPROVED"

    problems: list[str] = []
    # Scan all reviews newest-first (safe key for non-approver reviews too)
    for r in reversed(reviews):
        if not isinstance(r, dict):
            continue
        body = str(r.get("body") or "")
        m = OVERRIDE_LINE_RE.search(body)
        if not m:
            continue
        state = r.get("state")
        who = str((r.get("user") or {}).get("login") or "").lower()
        cid = str(r.get("commit_id") or "")
        if state != "APPROVED":
            problems.append(f"override review by {who or '?'} has state {state!r}, not APPROVED")
            continue
        if who != approver_lower:
            problems.append(f"override review by {who or 'nobody'}, not {approver}")
            continue
        if cid != head_sha:
            problems.append(f"override review is on commit {cid[:8]}, not head {head_sha[:8]} (a push voids it)")
            continue
        if m.group("id").strip() != bump_id:
            problems.append(f"override review names {m.group('id')!r}, not {bump_id!r}")
            continue
        return True, f"explicit APPROVED review override on {head_sha[:8]} by {approver}"
    detail = "; ".join(problems) if problems else f"no APPROVED review with `evolution-override: {bump_id}` by {approver}"
    return False, detail


def _fetch_pr_reviews() -> list[dict[str, Any]] | None:
    repo = os.environ.get("GITHUB_REPOSITORY", "").strip()
    pr = os.environ.get("PR_NUMBER", "").strip()
    if not repo or not pr:
        return None
    proc = subprocess.run(
        ["gh", "api", f"repos/{repo}/pulls/{pr}/reviews", "--paginate", "--jq", ".[]"],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        fail(f"could not read PR reviews to verify evolution override: {proc.stderr.strip()[:160]}")
    return [json.loads(line) for line in proc.stdout.splitlines() if line.strip()]


def check_preservation(
    base_manifests: dict[str, LibraryManifest],
    head_manifests: dict[str, LibraryManifest],
    base_sources: dict[str, str],
    head_sources: dict[str, str],
    upstream_updates: dict[str, Any] | None,
) -> tuple[int, int, dict[str, list[str]], list[str]]:
    """Compute exact integer `(eligible, preserved, missing_by_lib, errors)` across all intake libraries.

    A theorem counts as preserved ONLY when its exact `name` AND `statement` match `base` AND `head`
    carries a valid Gate 2 verdict (`via` in `{'equal', 'implies'}`), closing Hacktron CMO-FD-13.
    """
    errs: list[str] = []
    excluded: set[str] = set()

    if upstream_updates is not None:
        if not isinstance(upstream_updates, dict) or upstream_updates.get("schema") != 1:
            errs.append("upstream-updates.json: must have schema == 1")
        else:
            libs = upstream_updates.get("libraries")
            if not isinstance(libs, dict):
                errs.append("upstream-updates.json: 'libraries' must be a JSON object")
            else:
                for lib, spec in sorted(libs.items()):
                    if not LIB_KEY_RE.fullmatch(lib):
                        errs.append(f"upstream-updates.json: invalid library key {lib!r}")
                        continue
                    if not isinstance(spec, dict):
                        errs.append(f"upstream-updates.json[{lib}]: must be an object")
                        continue
                    old_c = spec.get("old_commit")
                    new_c = spec.get("new_commit")
                    reason = spec.get("reason")
                    if not (isinstance(old_c, str) and SHA_RE.fullmatch(old_c) and isinstance(new_c, str) and SHA_RE.fullmatch(new_c)):
                        errs.append(f"upstream-updates.json[{lib}]: old_commit and new_commit must be 40-char hex SHAs")
                        continue
                    if old_c == new_c:
                        errs.append(f"upstream-updates.json[{lib}]: old_commit == new_commit (not an upstream update)")
                        continue
                    if not isinstance(reason, str) or len(reason.strip()) < 10 or len(reason) > 300:
                        errs.append(f"upstream-updates.json[{lib}]: reason must be 10..300 chars")
                        continue
                    # Verify old_commit matches base and new_commit matches head (prevent fake exclusions)
                    base_known = set(base_manifests.get(lib, EMPTY_MANIFEST).commits)
                    if lib in base_sources:
                        base_known.add(base_sources[lib])
                    head_known = set(head_manifests.get(lib, EMPTY_MANIFEST).commits)
                    if lib in head_sources:
                        head_known.add(head_sources[lib])
                    if old_c not in base_known:
                        errs.append(f"upstream-updates.json[{lib}]: old_commit {old_c[:10]} does not match base tree")
                        continue
                    if new_c not in head_known:
                        errs.append(f"upstream-updates.json[{lib}]: new_commit {new_c[:10]} does not match head tree")
                        continue
                    if not head_manifests.get(lib, EMPTY_MANIFEST).statements:
                        errs.append(f"upstream-updates.json[{lib}]: library has 0 theorems at head (cannot exclude deleted library)")
                        continue
                    excluded.add(lib)

    eligible = 0
    preserved = 0
    missing_by_lib: dict[str, list[str]] = {}
    for lib in sorted(base_manifests):
        if lib in excluded:
            continue
        base_m = base_manifests[lib]
        head_m = head_manifests.get(lib, EMPTY_MANIFEST)
        eligible += len(base_m.statements)
        miss: list[str] = []
        used_head: set[str] = set()
        for name, base_stmt in sorted(base_m.statements.items()):
            head_stmt = head_m.statements.get(name)
            head_via = head_m.via.get(name, "")
            if name not in used_head and head_stmt is not None and head_stmt == base_stmt and head_via in VALID_GATE2_VIA:
                used_head.add(name)
                preserved += 1
                continue
            mapped = head_m.base_records.get(name)
            if mapped is not None:
                mapped_head_name, rec_base_stmt, rec_via = mapped
                if (
                    mapped_head_name not in used_head
                    and mapped_head_name in head_m.statements
                    and head_m.via.get(mapped_head_name, "") in VALID_GATE2_VIA
                    and rec_base_stmt == base_stmt
                    and rec_via in VALID_GATE2_VIA
                ):
                    used_head.add(mapped_head_name)
                    preserved += 1
                    continue
            miss.append(name)
        if miss:
            missing_by_lib[lib] = miss
    return eligible, preserved, missing_by_lib, errs


def check_seed(base: str, head: str, bump_id: str, files: list[tuple[str, str]]) -> None:
    base_ref = _effective_base_ref()
    if not is_valid_evolution_branch(base_ref, bump_id):
        fail(
            f"evolution-seed for {bump_id} may ONLY target branch 'evolution' or 'evolution/{bump_id}' "
            f"(got base ref {base_ref!r}; NEVER main)"
        )

    seed_path = f"data/evolution/{bump_id}/seed.json"
    seed = _read_json_blob(head, seed_path)
    if not isinstance(seed, dict):
        fail(f"{seed_path}: must be a JSON object")

    errs: list[str] = []
    if seed.get("schema") != 1:
        errs.append(f"{seed_path}.schema: must be 1")
    if seed.get("bump_id") != bump_id:
        errs.append(f"{seed_path}.bump_id: must equal {bump_id!r}")
    if seed.get("target_mathlib") != bump_id:
        errs.append(f"{seed_path}.target_mathlib: must equal {bump_id!r}")
    base_tc = (blob(base, "lean-toolchain") or b"").decode("utf-8", errors="replace").strip()
    head_tc = (blob(head, "lean-toolchain") or b"").decode("utf-8", errors="replace").strip()
    if seed.get("base_toolchain") != base_tc:
        errs.append(f"{seed_path}.base_toolchain: {seed.get('base_toolchain')!r} != base lean-toolchain {base_tc!r}")
    target_tc = seed.get("target_toolchain")
    if not isinstance(target_tc, str) or not TOOLCHAIN_RE.fullmatch(target_tc):
        errs.append(f"{seed_path}.target_toolchain: invalid Lean >= v4.33 toolchain {target_tc!r}")
    elif head_tc != target_tc:
        errs.append(f"lean-toolchain at head ({head_tc!r}) != {seed_path}.target_toolchain ({target_tc!r})")
    bc = seed.get("base_commit")
    base_sha = run("rev-parse", "--verify", "-q", f"{base}^{{commit}}", check=False).strip() or base
    if not isinstance(bc, str) or not SHA_RE.fullmatch(bc) or bc != base_sha:
        errs.append(f"{seed_path}.base_commit: {bc!r} must equal exact base commit {base_sha!r}")

    # Verify baseline_intake_counts matches base's real data/intake/*/manifest.jsonl byte-for-byte in count
    base_manifests = _read_intake_manifests(base)
    expected_counts = {lib: len(v.statements) for lib, v in base_manifests.items()}
    recorded_counts = seed.get("baseline_intake_counts")
    if recorded_counts != expected_counts:
        errs.append(
            f"{seed_path}.baseline_intake_counts does not match actual base manifests "
            f"(expected {len(expected_counts)} libs / {sum(expected_counts.values())} theorems)"
        )

    parity_errs = _validate_parity_proof(seed.get("feature_parity_proof"), str(target_tc or ""), f"{seed_path}.feature_parity_proof")
    errs.extend(parity_errs)
    if not parity_errs and isinstance(seed.get("feature_parity_proof"), dict):
        errs.extend(
            _fetch_verified_parity_proof(
                seed["feature_parity_proof"],
                base_sha,
                head,
                base_sha,
                bump_id,
                str(target_tc or ""),
                f"{seed_path}.feature_parity_proof",
            )
        )

    # Strict path allowlist: only seed files + removal of base intake libraries + seed.json + M-only tier compat
    errs.extend(check_allowed_paths("evolution-seed", bump_id, files, base_manifests=base_manifests))
    errs.extend(_check_tier_compat_diffs(base, head, files))

    if errs:
        fail("evolution-seed refused:\n  " + "\n  ".join(errs[:20]))
    print(
        f"evolution-seed ok: {bump_id} ({base_tc} -> {target_tc}), "
        f"recorded baseline {len(expected_counts)} intake libraries ({sum(expected_counts.values())} theorems), "
        f"feature parity verified for {len(REQUIRED_PARITY_TOOLS)} tools"
    )


def check_promote(base: str, head: str, bump_id: str, files: list[tuple[str, str]]) -> None:
    base_ref = _effective_base_ref()
    if base_ref != "main":
        fail(f"evolution-promote for {bump_id} must target 'main' exactly (got PR_BASE_REF={base_ref!r})")

    grad_path = f"data/evolution/{bump_id}/graduation.json"
    grad = _read_json_blob(head, grad_path)
    if not isinstance(grad, dict):
        fail(f"{grad_path}: must be a JSON object")

    errs: list[str] = []
    if grad.get("schema") != 1:
        errs.append(f"{grad_path}.schema: must be 1")
    if grad.get("bump_id") != bump_id:
        errs.append(f"{grad_path}.bump_id: must equal {bump_id!r}")
    evo_branch_raw = grad.get("evolution_branch")
    evo_branch = evo_branch_raw if isinstance(evo_branch_raw, str) and is_valid_evolution_branch(evo_branch_raw, bump_id) else ""
    if not evo_branch:
        errs.append(f"{grad_path}.evolution_branch: must be 'evolution' or 'evolution/{bump_id}'")

    head_tc = (blob(head, "lean-toolchain") or b"").decode("utf-8", errors="replace").strip()
    target_tc = grad.get("target_toolchain")
    if not isinstance(target_tc, str) or not TOOLCHAIN_RE.fullmatch(target_tc):
        errs.append(f"{grad_path}.target_toolchain: invalid Lean >= v4.33 toolchain {target_tc!r}")
    elif head_tc != target_tc:
        errs.append(f"lean-toolchain at head ({head_tc!r}) != {grad_path}.target_toolchain ({target_tc!r})")

    # Non-circular cryptographic tree bindings for Tengoku/ and data/intake/ (fail closed if missing)
    actual_tengoku_tree = run("rev-parse", "--verify", "-q", f"{head}:Tengoku", check=False).strip()
    actual_intake_tree = run("rev-parse", "--verify", "-q", f"{head}:data/intake", check=False).strip()
    if not SHA_RE.fullmatch(actual_tengoku_tree) or grad.get("tengoku_tree_sha") != actual_tengoku_tree:
        errs.append(f"{grad_path}.tengoku_tree_sha ({grad.get('tengoku_tree_sha')!r}) != actual {actual_tengoku_tree!r}")
    if not SHA_RE.fullmatch(actual_intake_tree) or grad.get("data_intake_tree_sha") != actual_intake_tree:
        errs.append(f"{grad_path}.data_intake_tree_sha ({grad.get('data_intake_tree_sha')!r}) != actual {actual_intake_tree!r}")

    # Independent check (Rust nanoda + bookkeeper or sharded independent-check) verified against real CI run & artifact
    errs.extend(
        _verify_independent_check(
            grad.get("independent_check"),
            head,
            str(target_tc or ""),
            actual_tengoku_tree,
            actual_intake_tree,
            f"{grad_path}.independent_check",
        )
    )
    ic_commit_str = str(grad["independent_check"].get("commit") or "") if isinstance(grad.get("independent_check"), dict) else ""
    bind_branch = evo_branch or f"evolution/{bump_id}"
    errs.extend(
        _verify_evolution_branch_binding(head, bump_id, ic_commit_str, actual_tengoku_tree, actual_intake_tree, evo_branch=bind_branch)
    )
    evo_sha = run("rev-parse", "--verify", "-q", f"refs/remotes/origin/{bind_branch}^{{commit}}", check=False).strip()

    base_sha = run("rev-parse", "--verify", "-q", f"{base}^{{commit}}", check=False).strip() or base
    parity_errs = _validate_parity_proof(grad.get("feature_parity_proof"), str(target_tc or ""), f"{grad_path}.feature_parity_proof")
    errs.extend(parity_errs)
    parity_head_sha = ""
    if not parity_errs and isinstance(grad.get("feature_parity_proof"), dict):
        parity_head_sha = str(grad["feature_parity_proof"]["head_sha"])
        errs.extend(
            _fetch_verified_parity_proof(
                grad["feature_parity_proof"],
                base_sha,
                head,
                ic_commit_str,
                bump_id,
                str(target_tc or ""),
                f"{grad_path}.feature_parity_proof",
            )
        )

    base_manifests = _read_intake_manifests(base)
    head_manifests = _read_intake_manifests(head)

    # Strict affirmative path allowlist bound to real intake-library namespaces only (+ M-only tier compat)
    errs.extend(check_allowed_paths("evolution-promote", bump_id, files, base_manifests=base_manifests, head_manifests=head_manifests))
    errs.extend(_check_tier_compat_diffs(base, head, files))
    errs.extend(_verify_intake_reports(head, head_manifests))
    errs.extend(
        _verify_intake_slsa_provenance(
            base,
            head,
            files,
            head_manifests,
            expected_factory_sha=parity_head_sha,
            evo_sha=evo_sha if SHA_RE.fullmatch(evo_sha) else None,
            bump_id=bump_id,
        )
    )

    # Every intake manifest at head must be compiled on target_toolchain
    for lib, manifest in sorted(head_manifests.items()):
        bad_tcs = sorted(t for t in manifest.toolchains if t != target_tc)
        if bad_tcs:
            errs.append(f"data/intake/{lib}/manifest.jsonl: records carry toolchain {bad_tcs}, expected {target_tc}")

    updates_path = f"data/evolution/{bump_id}/upstream-updates.json"
    upstream_updates = _read_json_blob(head, updates_path) if blob(head, updates_path) is not None else None

    eligible, preserved, missing_by_lib, pres_errs = check_preservation(
        base_manifests,
        head_manifests,
        _read_sources_commits(base),
        _read_sources_commits(head),
        upstream_updates,
    )
    errs.extend(pres_errs)

    missing_total = eligible - preserved
    meets_9999 = eligible == 0 or (preserved * 10000 >= eligible * PRESERVATION_FLOOR_BPS)
    override_note = ""

    if not meets_9999:
        override_path = f"data/evolution/{bump_id}/override.json"
        if blob(head, override_path) is None:
            pct = (preserved * 100.0 / eligible) if eligible else 100.0
            errs.append(
                f"preservation floor failed: {preserved}/{eligible} ({pct:.4f}%) < 99.99% "
                f"({missing_total} missing across {len(missing_by_lib)} libraries); "
                f"requires {override_path} approved by {OVERRIDE_APPROVER}"
            )
        else:
            ov = _read_json_blob(head, override_path)
            if not isinstance(ov, dict):
                errs.append(f"{override_path}: must be a JSON object")
            else:
                if ov.get("schema") != 1:
                    errs.append(f"{override_path}.schema: must be 1")
                if ov.get("bump_id") != bump_id:
                    errs.append(f"{override_path}.bump_id: must equal {bump_id!r}")
                if str(ov.get("approved_by") or "").lower() != OVERRIDE_APPROVER.lower():
                    errs.append(f"{override_path}.approved_by: must be {OVERRIDE_APPROVER!r}")
                floor_bps = ov.get("approved_floor_bps")
                if not _is_int(floor_bps) or not (0 <= floor_bps <= 9998):
                    errs.append(f"{override_path}.approved_floor_bps: must be integer in 0..9998")
                elif preserved * 10000 < eligible * floor_bps:
                    errs.append(f"preservation {preserved}/{eligible} falls below even approved_floor_bps={floor_bps}")
                max_miss = ov.get("max_missing_theorems")
                if not _is_int(max_miss) or max_miss < missing_total:
                    errs.append(f"{override_path}.max_missing_theorems ({max_miss!r}) < actual missing ({missing_total})")
                reason = ov.get("reason")
                if not isinstance(reason, str) or len(reason.strip()) < MIN_REASON_CHARS or len(reason) > 500:
                    errs.append(f"{override_path}.reason: must be {MIN_REASON_CHARS}..500 chars")
                reviews = _fetch_pr_reviews()
                if reviews is not None:
                    head_sha = os.environ.get("HEAD_SHA") or run("rev-parse", head).strip()
                    rev_ok, rev_msg = verify_override_review(reviews, OVERRIDE_APPROVER, head_sha, bump_id)
                    if not rev_ok:
                        errs.append(f"override review verification failed: {rev_msg}")
                    else:
                        override_note = f" [WAIVED by {OVERRIDE_APPROVER}: {rev_msg}]"
                else:
                    errs.append("override review verification failed: PR context (GITHUB_REPOSITORY/PR_NUMBER) unavailable")

    if errs:
        fail("evolution-promote refused:\n  " + "\n  ".join(errs[:20]))

    pct = (preserved * 100.0 / eligible) if eligible else 100.0
    print(
        f"evolution-promote ok: {bump_id} ({target_tc}), "
        f"preserved {preserved}/{eligible} eligible intake theorems ({pct:.4f}%, missing {missing_total}){override_note}"
    )


def main(argv: list[str] | None = None) -> None:
    args = sys.argv[1:] if argv is None else argv
    if len(args) < 2:
        fail("usage: evolution_check.py <base> <head>")
    base, head = args[0], args[1]
    files = changed_files(base, head)
    cls, bump_id = detect_evolution_class(files)
    if is_evolution_sync(base, head):
        check_sync(base, head, files)
    elif cls == "evolution-seed" and bump_id:
        check_seed(base, head, bump_id, files)
    elif cls == "evolution-promote" and bump_id:
        if _effective_base_ref() == "evolution":
            # A PR targeting permanent `evolution` carrying a prior bump's `graduation.json` from `origin/main`
            # is a stale/tampered `evolution-sync` attempt; report the exact sync failure (always fails closed).
            check_sync(base, head, files)
        else:
            check_promote(base, head, bump_id, files)
    elif _effective_base_ref() == "evolution" and files and not _has_evolution_marker(files):
        check_sync(base, head, files)
    else:
        fail("diff is neither a valid evolution-seed, evolution-promote, nor evolution-sync PR")


if __name__ == "__main__":
    main()
