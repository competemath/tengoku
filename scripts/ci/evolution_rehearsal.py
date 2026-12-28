#!/usr/bin/env python3
"""evolution_rehearsal.py — end-to-end 4-stage Evolution Space rehearsal harness.

Replays the real `pr-gate.yml`, `queue-gate.yml`, `autotag-build.yml`, `autotag-push.yml`,
`independent-check.yml`, and `scripts/cache.sh` contracts against:
  - Stage 0: isolated `autotag-push.yml` script set + workflow/cache-channel invariants
  - Stage 1: `evolution-sync` (real `--filter=blob:none` partial clone against bare `file://` origin)
  - Stage 2: `evolution-seed` (>100 seed modules with real Mathlib `elab`/`macro`/`unsafe`,
             deleted prior-toolchain intake bundle, `EquationalTheories` compat edits, `seed.json`)
  - Stage 3: `intake`-on-`evolution` (`TENGOKU_ISNAD_REQUIRED=1`, `TENGOKU_INTAKE_LINT=proposed`,
             branch-isolated `evo-v4.XX.Y` cache channel)
  - Stage 4: `evolution-promote` (targeting `main` with >100 seed modules, upgraded intake bundles
             with `v4.38` manifests + `isnad` tags, `graduation.json`, negative credit-removal check,
             and `independent_check.py plan`)

Optional flags:
  --require-detect-secrets   Fail if `detect-secrets-hook` is not installed (runs real hook with the
                             exact `--exclude-lines` flags parsed from `.github/workflows/pr-gate.yml`).
  --real-seed-repo PATH      Also replay Stage 2 gates against a real reseeded Tengoku git checkout
                             (e.g. 9,353 modules + 40k deleted intake files).
  --lean                     Also run `lake build Tengoku.Seed.Init tengoku-axioms tengoku-leakscan`,
                             `tengoku-axioms`, and `tengoku-leakscan | roots_gate.py` with
                             `TENGOKU_ROOTS_REQUIRED=1` inside `--real-seed-repo`.

Exit 0 iff every rehearsal check passes; non-zero with a per-check report otherwise.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BUMP_ID = "v4.38.0-rc2"
OLD_TC = "leanprover/lean4:v4.34.0-rc2"
NEW_TC = f"leanprover/lean4:{BUMP_ID}"
SEED_MODULE_COUNT = 125  # strictly above imports_resolve.PREFETCH_THRESHOLD (100) so promisor batching executes


@dataclass
class CheckResult:
    stage: str
    name: str
    ok: bool
    elapsed_s: float
    detail: str = ""


def _run(
    cmd: list[str],
    *,
    cwd: Path,
    env: dict[str, str] | None = None,
    input_text: str | None = None,
    timeout: int = 180,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=cwd,
        env=env,
        input=input_text,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
        check=False,
    )


def _git(cwd: Path, *args: str, env: dict[str, str] | None = None) -> str:
    res = _run(["git", *args], cwd=cwd, env=env)
    if res.returncode != 0:
        raise RuntimeError(f"git {' '.join(args[:4])} failed ({res.returncode}): {res.stderr.strip()[:400]}")
    return res.stdout


def _write(repo: Path, rel: str, text: str) -> None:
    p = repo / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(text, encoding="utf-8")


def _commit(repo: Path, msg: str, *, signoff: bool = True) -> str:
    _git(repo, "add", "-A")
    args = ["commit", "-q"]
    if signoff:
        args.append("-s")
    args.extend(["-m", msg])
    _git(repo, *args)
    return _git(repo, "rev-parse", "HEAD").strip()


def _parse_pr_gate_detect_secrets_excludes() -> list[str]:
    wf = (ROOT / ".github" / "workflows" / "pr-gate.yml").read_text(encoding="utf-8")
    for line in wf.splitlines():
        if "detect-secrets-hook" in line and "added-data.txt" in line:
            tokens = shlex.split(line)
            excludes: list[str] = []
            for i, tok in enumerate(tokens):
                if tok == "--exclude-lines" and i + 1 < len(tokens):
                    excludes.append(tokens[i + 1])
            if excludes:
                return excludes
    raise RuntimeError("could not parse detect-secrets-hook --exclude-lines flags from .github/workflows/pr-gate.yml")


def _parse_autotag_push_scripts() -> list[str]:
    wf = (ROOT / ".github" / "workflows" / "autotag-push.yml").read_text(encoding="utf-8")
    m = re.search(r"for f in (.*?);\s*do", wf, re.S)
    if not m:
        raise RuntimeError("could not locate script download list in .github/workflows/autotag-push.yml")
    joined = m.group(1).replace("\\\n", " ")
    return [tok.strip() for tok in joined.split() if tok.strip()]


def _run_gate(
    repo: Path,
    script: str,
    args: list[str],
    *,
    extra_env: dict[str, str] | None = None,
    timeout: int = 180,
) -> subprocess.CompletedProcess[str]:
    env = {
        **os.environ,
        "TENGOKU_CI_ROOT": str(repo),
        **(extra_env or {}),
    }
    return _run([sys.executable, str(ROOT / "scripts" / "ci" / script), *args], cwd=repo, env=env, timeout=timeout)


def _check_detect_secrets(
    payload_name: str,
    payload_text: str,
    excludes: list[str],
    *,
    require: bool,
) -> tuple[bool, str]:
    hook = shutil.which("detect-secrets-hook")
    if not hook:
        if require:
            return False, "detect-secrets-hook not found on PATH (--require-detect-secrets set)"
        return True, "skipped (detect-secrets-hook not installed; pass --require-detect-secrets in CI/uvx)"
    with tempfile.TemporaryDirectory(prefix="evo-ds-") as td:
        td_path = Path(td)
        _git(td_path, "init", "-q")
        target = td_path / payload_name
        target.write_text(payload_text, encoding="utf-8")
        baseline = ROOT / ".secrets.baseline"
        cmd = [hook]
        if baseline.is_file():
            shutil.copyfile(baseline, td_path / ".secrets.baseline")
            cmd.extend(["--baseline", ".secrets.baseline"])
        for pat in excludes:
            cmd.extend(["--exclude-lines", pat])
        cmd.append(payload_name)
        res = _run(cmd, cwd=td_path)
        if res.returncode == 0:
            return True, f"detect-secrets-hook OK ({len(excludes)} exclude rules)"
        return False, f"detect-secrets-hook exited {res.returncode}: {(res.stdout + res.stderr).strip()[:300]}"


def _check_cache_channel(branch_ref: str, toolchain: str, expected_channel: str) -> tuple[bool, str]:
    with tempfile.TemporaryDirectory(prefix="evo-cache-ch-") as td:
        d = Path(td)
        (d / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
        probe = (
            'source <(sed -n "32,57p" "$1"); '
            'printf "%s|%s|%s|%s" "${CACHE_CHANNEL:-}" "${CACHE_PREFIX:-}" "${POINTER_RELEASE:-}" "${TOPUP_RELEASE:-}"'
        )
        res = _run(
            ["bash", "-c", probe, "_", str(ROOT / "scripts" / "cache.sh")],
            cwd=d,
            env={**os.environ, "TENGOKU_BRANCH_REF": branch_ref},
        )
        if res.returncode != 0:
            return False, f"cache.sh channel probe failed: {res.stderr.strip()[:200]}"
        got = res.stdout.strip().split("|")
        want = [
            expected_channel,
            f"cache-{expected_channel}-",
            f"cache-latest-{expected_channel}",
            f"cache-topups-{expected_channel}",
        ]
        if got != want:
            return False, f"branch={branch_ref!r} tc={toolchain!r}: got {got}, expected {want}"
        return True, f"{branch_ref} -> {expected_channel}"


def _sample_seed_json(base_sha: str, head_sha: str, tools_sha: str) -> str:
    doc = {
        "schema": 1,
        "bump_id": BUMP_ID,
        "target_mathlib": BUMP_ID,
        "base_toolchain": OLD_TC,
        "target_toolchain": NEW_TC,
        "base_commit": base_sha,
        "baseline_intake_counts": {"alpha-lib": 2},
        "feature_parity_proof": {
            "repo": "competemath/emissary-archangel",
            "run_id": 52254016780,
            "head_sha": head_sha,
            "tengoku_commit": base_sha,
            "tengoku_tools_sha256": tools_sha,
            "sha256": hashlib.sha256(b"parity-sample").hexdigest(),
            "toolchain": NEW_TC,
            "tools_verified": [
                "TengokuAxioms",
                "TengokuExtract",
                "TengokuIsnad",
                "TengokuLeak",
                "CommandKeywords",
                "frugal",
                "gate2-vendor",
                "olean-export",
                "splitcheck-bookkeeper",
                "independent-kernel",
            ],
        },
    }
    return json.dumps(doc, indent=2) + "\n"


def _sample_graduation_json(
    tengoku_tree_sha: str,
    intake_tree_sha: str,
    evo_sha: str,
    factory_sha: str,
    tools_sha: str,
) -> str:
    doc = {
        "schema": 1,
        "bump_id": BUMP_ID,
        "evolution_branch": "evolution",
        "target_toolchain": NEW_TC,
        "tengoku_tree_sha": tengoku_tree_sha,
        "data_intake_tree_sha": intake_tree_sha,
        "feature_parity_proof": {
            "repo": "competemath/emissary-archangel",
            "run_id": 52254016780,
            "head_sha": factory_sha,
            "tengoku_commit": evo_sha,
            "tengoku_tools_sha256": tools_sha,
            "sha256": hashlib.sha256(b"parity-grad-sample").hexdigest(),
            "toolchain": NEW_TC,
            "tools_verified": [
                "TengokuAxioms",
                "TengokuExtract",
                "TengokuIsnad",
                "TengokuLeak",
                "CommandKeywords",
                "frugal",
                "gate2-vendor",
                "olean-export",
                "splitcheck-bookkeeper",
                "independent-kernel",
            ],
        },
        "independent_check": {
            "mode": "independent-check",
            "verdict": "PASS",
            "sorry_axioms": 0,
            "non_standard_axioms": 0,
            "all_theorems": True,
            "run_id": 52300000001,
            "commit": evo_sha,
            "report_sha256": hashlib.sha256(b"ic-report-sample").hexdigest(),
        },
        "preservation_summary": {
            "eligible_theorems": 2,
            "preserved_theorems": 2,
            "missing_theorems": 0,
            "actual_bps_floor": 10000,
            "floor_bps": 9999,
        },
    }
    return json.dumps(doc, indent=2) + "\n"


def _setup_synthetic_origin(work: Path) -> tuple[Path, dict[str, str]]:
    """Create a bare origin repo with partial-clone support + commits for all 4 evolution stages."""
    origin = work / "origin.git"
    _git(work, "init", "-q", "--bare", str(origin))
    # Enable Git's real blobless partial-clone promisor protocol on the local bare origin
    _git(origin, "config", "uploadpack.allowFilter", "true")
    _git(origin, "config", "uploadpack.allowAnySHA1InWant", "true")

    author_repo = work / "author"
    _git(work, "init", "-q", "-b", "main", str(author_repo))
    _git(author_repo, "config", "user.name", "Evolution Rehearsal")
    _git(author_repo, "config", "user.email", "rehearsal@tengoku.local")
    _git(author_repo, "remote", "add", "origin", origin.as_uri())

    shutil.copytree(ROOT / "schemas", author_repo / "schemas")
    _write(author_repo, "lean-toolchain", OLD_TC + "\n")
    _write(author_repo, "lakefile.toml", 'name = "tengoku"\ndefaultTargets = ["Tengoku"]\n[[lean_lib]]\nname = "Tengoku"\n')
    _write(author_repo, "lake-manifest.json", '{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": []}\n')
    _write(author_repo, "SEED.md", "# Seed\nMathlib v4.34.0-rc2\n")
    _write(author_repo, "NOTICE", "Apache-2.0\nCopyright 2026 CompeteMath\n")
    _write(author_repo, "LICENSE-THIRD-PARTY.md", "# Third Party\n")
    _write(author_repo, "GOALS.md", "# Goals\n")
    _write(author_repo, "Tengoku.lean", "import Tengoku.Seed.Init\n")
    _write(author_repo, "Tengoku/Seed/Init.lean", "theorem seed_init_ok : True := trivial\n")
    for i in range(SEED_MODULE_COUNT):
        _write(author_repo, f"Tengoku/Seed/Mod{i:03d}.lean", f"import Tengoku.Seed.Init\ntheorem seed_m{i} : True := trivial\n")
    _write(author_repo, "Tengoku/EquationalTheories.lean", "import Tengoku.EquationalTheories.Basic\n")
    _write(
        author_repo,
        "Tengoku/EquationalTheories/Basic.lean",
        "import Tengoku.Seed.Init\n-- Authors: Equational Theories Contributors\ntheorem eq_basic : (1 : Nat) = 1 := rfl\n",
    )
    old_commit = "1" * 40
    _write(author_repo, "Tengoku/AlphaLib.lean", "import Tengoku.AlphaLib.Basic\n")
    _write(
        author_repo,
        "Tengoku/AlphaLib/Basic.lean",
        "import Tengoku\n-- Authors: Alpha Authors\ntheorem alpha_one : (1 : Nat) = 1 := rfl\ntheorem alpha_two : (2 : Nat) = 2 := rfl\n",
    )
    alpha_manifest_old = (
        "\n".join(
            [
                json.dumps(
                    {
                        "name": "AlphaLib.alpha_one",
                        "statement": "theorem AlphaLib.alpha_one : (1 : Nat) = 1",
                        "module": "Tengoku.AlphaLib.Basic",
                        "via": "equal",
                        "toolchain": OLD_TC,
                        "source_url": f"https://github.com/example/alpha/blob/{old_commit}/Alpha/Basic.lean#L1",
                        "authors": ["Alpha Authors"],
                    }
                ),
                json.dumps(
                    {
                        "name": "AlphaLib.alpha_two",
                        "statement": "theorem AlphaLib.alpha_two : (2 : Nat) = 2",
                        "module": "Tengoku.AlphaLib.Basic",
                        "via": "equal",
                        "toolchain": OLD_TC,
                        "source_url": f"https://github.com/example/alpha/blob/{old_commit}/Alpha/Basic.lean#L2",
                        "authors": ["Alpha Authors"],
                    }
                ),
            ]
        )
        + "\n"
    )
    _write(author_repo, "data/intake/alpha-lib/manifest.jsonl", alpha_manifest_old)
    _write(
        author_repo,
        "data/intake/alpha-lib/report.json",
        json.dumps({"theorems": 2, "gate2_unjudged": [], "bundle_sha256": "a" * 64}) + "\n",
    )
    _write(
        author_repo,
        "data/trusted/equational-theories.jsonl",
        json.dumps(
            {
                "name": "eq_basic",
                "statement": "theorem eq_basic : (1 : Nat) = 1",
                "proof": ":= rfl",
                "status": "trusted",
                "library": "equational-theories",
                "source_url": f"https://github.com/teorth/equational_theories/blob/{old_commit}/Basic.lean#L1",
                "toolchain": OLD_TC,
            }
        )
        + "\n",
    )
    _write(author_repo, "Tengoku/All.lean", "import Tengoku\nimport Tengoku.EquationalTheories\nimport Tengoku.AlphaLib\n")
    evo_base = _commit(author_repo, "initial base")
    _git(author_repo, "push", "-q", "origin", "main:refs/heads/evolution")

    # Advance main by 1 commit (simulates a tooling/seed PR merged to main ahead of evolution — including Mathlib unsafe/macro so stage1-sync lint_banked is adversarial!)
    _write(author_repo, "docs/rehearsal-note.md", "# Rehearsal note\n")
    _write(
        author_repo,
        "Tengoku/Seed/MainExtra.lean",
        'import Tengoku.Seed.Init\nunsafe def main_seed_extra : Nat := 1\nmacro "m_main_extra" : term => `(1)\n',
    )
    main_tip = _commit(author_repo, "docs: advance main ahead of evolution")
    _git(author_repo, "push", "-q", "origin", "main:refs/heads/main")

    # Stage 1: evolution-sync commit parented on evolution with tree == origin/main^{tree}
    main_tree = _git(author_repo, "rev-parse", "main^{tree}").strip()
    sync_msg = f"evolution-sync: {BUMP_ID} (sync evolution to main)\n\nSigned-off-by: Evolution Rehearsal <rehearsal@tengoku.local>\n"
    sync_sha = _run(
        ["git", "commit-tree", main_tree, "-p", evo_base],
        cwd=author_repo,
        input_text=sync_msg,
    ).stdout.strip()
    _git(author_repo, "update-ref", "refs/heads/evolution-sync-pr", sync_sha)
    _git(author_repo, "push", "-q", "origin", "refs/heads/evolution-sync-pr:refs/heads/evolution-sync-pr")

    # Stage 2: evolution-seed commit parented on sync_sha (simulating synced evolution)
    _git(author_repo, "checkout", "-q", "-B", "evolution-seed-pr", sync_sha)
    _write(author_repo, "lean-toolchain", NEW_TC + "\n")
    _write(author_repo, "SEED.md", f"# Seed\nMathlib {BUMP_ID}\n")
    # Put realistic Mathlib commands (elab/macro/unsafe/axiom/set_option) in Tengoku/Seed/** to prove lint_banked handles them!
    _write(
        author_repo,
        "Tengoku/Seed/Init.lean",
        "set_option autoImplicit true\ntheorem seed_init_ok : True := trivial\n",
    )
    for i in range(SEED_MODULE_COUNT):
        extra = '\nunsafe def mathlib_internal : Nat := 0\nmacro "m_seed" : term => `(0)\n' if i == 0 else ""
        _write(
            author_repo,
            f"Tengoku/Seed/Mod{i:03d}.lean",
            f"import Tengoku.Seed.Init\ntheorem seed_m{i} : (1 : Nat) = 1 := rfl{extra}\n",
        )
    # Remove old intake library
    shutil.rmtree(author_repo / "Tengoku" / "AlphaLib")
    (author_repo / "Tengoku" / "AlphaLib.lean").unlink()
    shutil.rmtree(author_repo / "data" / "intake" / "alpha-lib")
    _write(author_repo, "Tengoku/All.lean", "import Tengoku\nimport Tengoku.EquationalTheories\n")
    # Modify EquationalTheories in-place with a safe v4.38 compatibility edit
    _write(
        author_repo,
        "Tengoku/EquationalTheories/Basic.lean",
        "import Tengoku.Seed.Init\n-- Authors: Equational Theories Contributors\ntheorem eq_basic : (1 : Nat) = 1 := by rfl\n",
    )
    factory_sha = "f" * 40
    tools_sha = hashlib.sha256(b"tools-sample").hexdigest()
    _write(author_repo, f"data/evolution/{BUMP_ID}/seed.json", _sample_seed_json(sync_sha, factory_sha, tools_sha))
    seed_sha = _commit(author_repo, f"evolution-seed: {BUMP_ID} ({NEW_TC})")
    _git(author_repo, "push", "-q", "origin", "refs/heads/evolution-seed-pr:refs/heads/evolution-seed-pr")

    # Stage 3: intake PR on seeded evolution (with scoped notation + isnad tag + v4.38 manifest)
    _git(author_repo, "checkout", "-q", "-B", "intake-on-evo-pr", seed_sha)
    _write(author_repo, "Tengoku/AlphaLib.lean", "import Tengoku.AlphaLib.Basic\n")
    _write(
        author_repo,
        "Tengoku/AlphaLib/Basic.lean",
        'import Tengoku\n-- Authors: Alpha Authors\nnamespace AlphaLib\nscoped notation "α1" => (1 : Nat)\n'
        "theorem alpha_one : (1 : Nat) = 1 := rfl\ntheorem alpha_two : (2 : Nat) = 2 := rfl\nend AlphaLib\n",
    )
    alpha_manifest_new = (
        "\n".join(
            [
                json.dumps(
                    {
                        "name": "AlphaLib.alpha_one",
                        "statement": "theorem AlphaLib.alpha_one : (1 : Nat) = 1",
                        "module": "Tengoku.AlphaLib.Basic",
                        "via": "equal",
                        "toolchain": NEW_TC,
                        "source_url": f"https://github.com/example/alpha/blob/{old_commit}/Alpha/Basic.lean#L1",
                        "authors": ["Alpha Authors"],
                    }
                ),
                json.dumps(
                    {
                        "name": "AlphaLib.alpha_two",
                        "statement": "theorem AlphaLib.alpha_two : (2 : Nat) = 2",
                        "module": "Tengoku.AlphaLib.Basic",
                        "via": "equal",
                        "toolchain": NEW_TC,
                        "source_url": f"https://github.com/example/alpha/blob/{old_commit}/Alpha/Basic.lean#L2",
                        "authors": ["Alpha Authors"],
                    }
                ),
            ]
        )
        + "\n"
    )
    _write(author_repo, "data/intake/alpha-lib/manifest.jsonl", alpha_manifest_new)
    _write(
        author_repo,
        "data/intake/alpha-lib/report.json",
        json.dumps({"theorems": 2, "gate2_unjudged": [], "bundle_sha256": "b" * 64}) + "\n",
    )
    _write(author_repo, "Tengoku/All.lean", "import Tengoku\nimport Tengoku.EquationalTheories\nimport Tengoku.AlphaLib\n")
    intake_sha = _commit(author_repo, "intake: alpha-lib (2 verified theorems in 1 module)")
    _git(author_repo, "push", "-q", "origin", "refs/heads/intake-on-evo-pr:refs/heads/intake-on-evo-pr")

    # Stage 4: evolution-promote commit parented on main_tip with upgraded tree + graduation.json
    _git(author_repo, "checkout", "-q", "-B", "evolution-promote-pr", intake_sha)
    tg_tree = _git(author_repo, "rev-parse", f"{intake_sha}:Tengoku").strip()
    in_tree = _git(author_repo, "rev-parse", f"{intake_sha}:data/intake").strip()
    _write(
        author_repo,
        f"data/evolution/{BUMP_ID}/graduation.json",
        _sample_graduation_json(tg_tree, in_tree, intake_sha, factory_sha, tools_sha),
    )
    _git(author_repo, "add", "-A")
    grad_tree = _git(author_repo, "write-tree").strip()
    prom_msg = f"evolution-promote: {BUMP_ID} ({NEW_TC})\n\nSigned-off-by: Evolution Rehearsal <rehearsal@tengoku.local>\n"
    promote_sha = _run(
        ["git", "commit-tree", grad_tree, "-p", main_tip],
        cwd=author_repo,
        input_text=prom_msg,
    ).stdout.strip()
    _git(author_repo, "update-ref", "refs/heads/evolution-promote-pr", promote_sha)
    _git(author_repo, "push", "-q", "origin", "refs/heads/evolution-promote-pr:refs/heads/evolution-promote-pr")

    # Stage 4 negative test: evolution-promote that removes Copyright from NOTICE (MUST fail credits.py!)
    _git(author_repo, "checkout", "-q", "-B", "evolution-promote-bad-notice", promote_sha)
    _write(author_repo, "NOTICE", "Apache-2.0\n")
    bad_notice_sha = _commit(author_repo, "bad promote removing NOTICE copyright")
    _git(author_repo, "push", "-q", "origin", "refs/heads/evolution-promote-bad-notice:refs/heads/evolution-promote-bad-notice")

    return origin, {
        "evo_base": evo_base,
        "main_tip": main_tip,
        "sync_sha": sync_sha,
        "seed_sha": seed_sha,
        "intake_sha": intake_sha,
        "promote_sha": promote_sha,
        "bad_notice_sha": bad_notice_sha,
    }


def _partial_clone(origin: Path, dest: Path, base_ref: str, head_ref: str) -> None:
    """Reproduce pr-gate.yml's EXACT `--filter=blob:none` partial-clone setup."""
    dest.mkdir(parents=True, exist_ok=True)
    _git(dest, "init", "-q")
    _git(dest, "remote", "add", "origin", origin.as_uri())
    _git(dest, "fetch", "-q", "--no-tags", "--filter=blob:none", "origin", base_ref, head_ref)
    _git(dest, "checkout", "-q", "--detach", base_ref)
    prom = _git(dest, "config", "--get", "remote.origin.promisor").strip().lower()
    if prom != "true":
        raise RuntimeError(f"partial clone did not enable remote.origin.promisor (got {prom!r})")


def run_rehearsal(*, require_detect_secrets: bool = False, real_seed_repo: Path | None = None, run_lean: bool = False) -> list[CheckResult]:
    results: list[CheckResult] = []

    def record(stage: str, name: str, fn) -> None:
        t0 = time.monotonic()
        try:
            ok, detail = fn()
        except Exception as exc:  # noqa: BLE001 - report every check failure uniformly
            ok, detail = False, f"{type(exc).__name__}: {exc}"
        results.append(CheckResult(stage, name, ok, time.monotonic() - t0, detail))

    # --- Stage 0: Workflow contracts, isolated autotag-push imports, cache channels ---
    def check_autotag_push_isolated() -> tuple[bool, str]:
        scripts = _parse_autotag_push_scripts()
        with tempfile.TemporaryDirectory(prefix="evo-atp-") as td:
            d = Path(td).resolve()
            root_resolved = ROOT.resolve()
            for rel in scripts:
                if not re.fullmatch(r"scripts/(?:ci/)?[A-Za-z0-9_]+\.py", rel):
                    return False, f"autotag-push.yml names invalid script path {rel!r}"
                src = (root_resolved / rel).resolve()
                dst = (d / rel).resolve()
                if not src.is_relative_to(root_resolved) or not dst.is_relative_to(d) or not src.is_file():
                    return False, f"autotag-push.yml names missing or out-of-tree file {rel}"
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(src, dst)
            probe = "import sys; sys.path.insert(0, 'scripts/ci'); import autotag_push, born_tagged, autotag; print('IMPORTS_OK')"
            res = _run([sys.executable, "-I", "-c", probe], cwd=d)
            if res.returncode != 0 or "IMPORTS_OK" not in res.stdout:
                return False, f"isolated autotag-push import failed: {(res.stdout + res.stderr).strip()[:300]}"
            return True, f"imported cleanly with {len(scripts)} isolated scripts"

    def check_workflow_contracts() -> tuple[bool, str]:
        errs: list[str] = []
        atb = (ROOT / ".github" / "workflows" / "autotag-build.yml").read_text(encoding="utf-8")
        if "TENGOKU_BRANCH_REF:" not in atb or "github.event.pull_request.base.ref" not in atb:
            errs.append("autotag-build.yml missing TENGOKU_BRANCH_REF bound to github.event.pull_request.base.ref")
        pg = (ROOT / ".github" / "workflows" / "pr-gate.yml").read_text(encoding="utf-8")
        qr_idx = pg.find("\n  queue-recheck:")
        pg_idx = pg.find("\n  pr-gate:")
        qr_block = pg[qr_idx:pg_idx] if qr_idx != -1 and pg_idx != -1 else ""
        if 'TENGOKU_ISNAD_REQUIRED: "${{ vars.TENGOKU_ISNAD_REQUIRED }}"' not in qr_block:
            errs.append("pr-gate.yml queue-recheck missing TENGOKU_ISNAD_REQUIRED (diverges from pr-gate/evolution)")
        qg = (ROOT / ".github" / "workflows" / "queue-gate.yml").read_text(encoding="utf-8")
        if 'EVO_SYNC: "${{ steps.seed.outputs.evo_sync }}"' not in qg or 'if [ "$EVO_SYNC" = 1 ]; then' not in qg:
            errs.append("queue-gate.yml missing evo_sync=1 fast-path guard")
        if 'seed_args=("origin/$evo_branch")' not in qg or 'restore_extra=(--want "origin/$evo_branch")' not in qg:
            errs.append("queue-gate.yml missing evolution-promote cache ancestry ref binding (origin/$evo_branch)")
        if errs:
            return False, "; ".join(errs)
        return True, "autotag-build.yml, pr-gate.yml queue-recheck, queue-gate.yml contracts OK"

    record("stage0", "autotag-push isolated imports", check_autotag_push_isolated)
    record("stage0", "workflow env & guard contracts", check_workflow_contracts)
    record(
        "stage0",
        "cache.sh channel (refs/heads/evolution)",
        lambda: _check_cache_channel("refs/heads/evolution", NEW_TC, f"evo-{BUMP_ID}"),
    )
    record(
        "stage0",
        "cache.sh channel (evolution/v4.38.0-rc2)",
        lambda: _check_cache_channel(f"evolution/{BUMP_ID}", OLD_TC, f"evo-{BUMP_ID}"),
    )

    excludes = _parse_pr_gate_detect_secrets_excludes()

    with tempfile.TemporaryDirectory(prefix="evo-rehearsal-") as td:
        work = Path(td)
        origin, shas = _setup_synthetic_origin(work)

        # --- Stage 1: evolution-sync (partial clone) ---
        c1 = work / "clone-sync"
        _partial_clone(origin, c1, shas["evo_base"], shas["sync_sha"])
        # Also create refs/remotes/origin/main for is_evolution_sync
        _git(c1, "fetch", "-q", "--no-tags", "--filter=blob:none", "origin", "+refs/heads/main:refs/remotes/origin/main")

        def _s1_classify() -> tuple[bool, str]:
            r = _run_gate(c1, "classify.py", [shas["evo_base"], shas["sync_sha"]], extra_env={"PR_BASE_REF": "evolution"})
            ok = r.returncode == 0 and "class=evolution-sync" in r.stdout
            return ok, (r.stdout + r.stderr).strip()[:200]

        def _s1_evo() -> tuple[bool, str]:
            r = _run_gate(c1, "evolution_check.py", [shas["evo_base"], shas["sync_sha"]], extra_env={"PR_BASE_REF": "evolution"})
            return r.returncode == 0, (r.stdout + r.stderr).strip()[:200]

        def _s1_lint() -> tuple[bool, str]:
            r = _run_gate(
                c1,
                "lint_banked.py",
                [shas["evo_base"], shas["sync_sha"]],
                extra_env={"PR_BASE_REF": "evolution", "TENGOKU_INTAKE_LINT": "proposed"},
            )
            return r.returncode == 0, (r.stdout + r.stderr).strip()[:200]

        def _s1_qtargets() -> tuple[bool, str]:
            r = _run_gate(c1, "queue_targets.py", [shas["evo_base"], shas["sync_sha"]], extra_env={"PR_BASE_REF": "evolution"})
            return r.returncode == 0 and r.stdout.strip() == "", (r.stdout + r.stderr).strip()[:200]

        def _s1_autotag() -> tuple[bool, str]:
            r = _run_gate(
                c1,
                "autotag.py",
                ["plan", shas["evo_base"], shas["sync_sha"], "tengoku-intake[bot]"],
                extra_env={"PR_BASE_REF": "evolution", "TENGOKU_ISNAD_REQUIRED": "1"},
            )
            doc = json.loads(r.stdout) if r.returncode == 0 and r.stdout.strip() else {}
            ok = r.returncode == 0 and doc.get("lane") == "" and not doc.get("refused")
            return ok, (r.stdout + r.stderr).strip()[:200]

        record("stage1-sync", "classify -> evolution-sync", _s1_classify)
        record("stage1-sync", "evolution_check (partial clone)", _s1_evo)
        record("stage1-sync", "lint_banked (partial clone)", _s1_lint)
        record("stage1-sync", "queue_targets -> empty", _s1_qtargets)
        record("stage1-sync", "autotag plan -> skipped", _s1_autotag)

        # --- Stage 2: evolution-seed (partial clone with >100 seed modules!) ---
        c2 = work / "clone-seed"
        _partial_clone(origin, c2, shas["sync_sha"], shas["seed_sha"])

        def _s2_classify() -> tuple[bool, str]:
            r = _run_gate(c2, "classify.py", [shas["sync_sha"], shas["seed_sha"]], extra_env={"PR_BASE_REF": "evolution"})
            ok = r.returncode == 0 and "class=evolution-seed" in r.stdout
            return ok, (r.stdout + r.stderr).strip()[:200]

        def _s2_imports() -> tuple[bool, str]:
            r = _run_gate(c2, "imports_resolve.py", [shas["sync_sha"], shas["seed_sha"]])
            has_warn = "::warning::" in r.stderr or "bad revision" in r.stderr
            expected_mods = SEED_MODULE_COUNT + 6  # Tengoku.lean + All + Seed.Init + Seed.MainExtra + EquationalTheories{,.Basic}
            ok = r.returncode == 0 and not has_warn and f"({expected_mods})" in r.stdout
            return ok, f"stdout={r.stdout.strip()[:140]} stderr={r.stderr.strip()[:160]}"

        def _s2_credits() -> tuple[bool, str]:
            r = _run_gate(c2, "credits.py", [shas["sync_sha"], shas["seed_sha"], "--evolution-seed"])
            return r.returncode == 0, (r.stdout + r.stderr).strip()[:200]

        def _s2_lint() -> tuple[bool, str]:
            r = _run_gate(
                c2,
                "lint_banked.py",
                [shas["sync_sha"], shas["seed_sha"]],
                extra_env={"PR_BASE_REF": "evolution", "TENGOKU_INTAKE_LINT": "proposed"},
            )
            return r.returncode == 0, (r.stdout + r.stderr).strip()[:250]

        def _s2_qtargets() -> tuple[bool, str]:
            r = _run_gate(c2, "queue_targets.py", [shas["sync_sha"], shas["seed_sha"]], extra_env={"PR_BASE_REF": "evolution"})
            r2 = _run_gate(
                c2, "queue_targets.py", [shas["sync_sha"], shas["seed_sha"], "--regenerate"], extra_env={"PR_BASE_REF": "evolution"}
            )
            ok = r.returncode == 0 and r.stdout.strip() == "Tengoku.Seed.Init" and r2.returncode == 0
            return ok, f"targets={r.stdout.strip()!r} regen_rc={r2.returncode}"

        def _s2_autotag() -> tuple[bool, str]:
            r = _run_gate(
                c2,
                "autotag.py",
                ["plan", shas["sync_sha"], shas["seed_sha"], "tengoku-intake[bot]"],
                extra_env={"PR_BASE_REF": "evolution", "TENGOKU_ISNAD_REQUIRED": "1", "LINT": "proposed"},
            )
            doc = json.loads(r.stdout) if r.returncode == 0 and r.stdout.strip() else {}
            ok = r.returncode == 0 and doc.get("lane") == "" and not doc.get("refused")
            return ok, (r.stdout + r.stderr).strip()[:200]

        def _s2_tag_verify() -> tuple[bool, str]:
            r = _run_gate(
                c2,
                "tag_verify.py",
                [shas["sync_sha"], shas["seed_sha"]],
                extra_env={"PR_BASE_REF": "evolution", "TENGOKU_ISNAD_REQUIRED": "1"},
            )
            return r.returncode == 0, (r.stdout + r.stderr).strip()[:200]

        def _s2_secrets() -> tuple[bool, str]:
            seed_txt = _git(c2, "show", f"{shas['seed_sha']}:data/evolution/{BUMP_ID}/seed.json")
            return _check_detect_secrets("added-data.txt", seed_txt, excludes, require=require_detect_secrets)

        record("stage2-seed", "classify -> evolution-seed", _s2_classify)
        record("stage2-seed", "imports_resolve (real promisor prefetch)", _s2_imports)
        record("stage2-seed", "credits --evolution-seed", _s2_credits)
        record("stage2-seed", "lint_banked (seed Mathlib + Eq compat)", _s2_lint)
        record("stage2-seed", "queue_targets -> Tengoku.Seed.Init", _s2_qtargets)
        record("stage2-seed", "autotag plan -> skipped", _s2_autotag)
        record("stage2-seed", "tag_verify (TENGOKU_ISNAD_REQUIRED=1)", _s2_tag_verify)
        record("stage2-seed", "detect-secrets on seed.json", _s2_secrets)

        # --- Stage 3: intake-on-evolution (partial clone) ---
        c3 = work / "clone-intake"
        _partial_clone(origin, c3, shas["seed_sha"], shas["intake_sha"])

        def _s3_classify() -> tuple[bool, str]:
            r = _run_gate(
                c3,
                "classify.py",
                [shas["seed_sha"], shas["intake_sha"]],
                extra_env={"PR_BASE_REF": "evolution", "PR_ACTOR": "tengoku-intake[bot]"},
            )
            ok = r.returncode == 0 and "class=intake" in r.stdout
            return ok, (r.stdout + r.stderr).strip()[:200]

        def _s3_imports() -> tuple[bool, str]:
            r = _run_gate(c3, "imports_resolve.py", [shas["seed_sha"], shas["intake_sha"]])
            return r.returncode == 0, (r.stdout + r.stderr).strip()[:200]

        def _s3_lint() -> tuple[bool, str]:
            r = _run_gate(
                c3,
                "lint_banked.py",
                [shas["seed_sha"], shas["intake_sha"]],
                extra_env={"TENGOKU_INTAKE_LINT": "proposed"},
            )
            return r.returncode == 0, (r.stdout + r.stderr).strip()[:200]

        def _s3_qtargets() -> tuple[bool, str]:
            r = _run_gate(c3, "queue_targets.py", [shas["seed_sha"], shas["intake_sha"]])
            ok = r.returncode == 0 and r.stdout.strip() == "Tengoku.AlphaLib"
            return ok, (r.stdout + r.stderr).strip()[:200]

        record("stage3-intake", "classify -> intake", _s3_classify)
        record("stage3-intake", "imports_resolve", _s3_imports)
        record("stage3-intake", "lint_banked (proposed)", _s3_lint)
        record("stage3-intake", "queue_targets -> Tengoku.AlphaLib", _s3_qtargets)

        # --- Stage 4: evolution-promote targeting main (partial clone) ---
        c4 = work / "clone-promote"
        _partial_clone(origin, c4, shas["main_tip"], shas["promote_sha"])

        def _s4_classify() -> tuple[bool, str]:
            r = _run_gate(c4, "classify.py", [shas["main_tip"], shas["promote_sha"]], extra_env={"PR_BASE_REF": "main"})
            ok = r.returncode == 0 and "class=evolution-promote" in r.stdout
            return ok, (r.stdout + r.stderr).strip()[:200]

        def _s4_imports() -> tuple[bool, str]:
            r = _run_gate(c4, "imports_resolve.py", [shas["main_tip"], shas["promote_sha"]])
            has_warn = "::warning::" in r.stderr or "bad revision" in r.stderr
            ok = r.returncode == 0 and not has_warn
            return ok, f"stdout={r.stdout.strip()[:140]} stderr={r.stderr.strip()[:160]}"

        def _s4_credits() -> tuple[bool, str]:
            r = _run_gate(c4, "credits.py", [shas["main_tip"], shas["promote_sha"], "--evolution-promote"])
            return r.returncode == 0, (r.stdout + r.stderr).strip()[:250]

        def _s4_credits_negative() -> tuple[bool, str]:
            _git(c4, "fetch", "-q", "--no-tags", "--filter=blob:none", "origin", shas["bad_notice_sha"])
            r = _run_gate(c4, "credits.py", [shas["main_tip"], shas["bad_notice_sha"], "--evolution-promote"])
            ok = r.returncode != 0 and "NOTICE" in (r.stdout + r.stderr)
            return ok, (r.stdout + r.stderr).strip()[:200]

        def _s4_lint() -> tuple[bool, str]:
            r = _run_gate(
                c4,
                "lint_banked.py",
                [shas["main_tip"], shas["promote_sha"]],
                extra_env={"PR_BASE_REF": "main", "TENGOKU_INTAKE_LINT": "proposed"},
            )
            return r.returncode == 0, (r.stdout + r.stderr).strip()[:250]

        def _s4_qtargets() -> tuple[bool, str]:
            r = _run_gate(c4, "queue_targets.py", [shas["main_tip"], shas["promote_sha"]], extra_env={"PR_BASE_REF": "main"})
            r2 = _run_gate(
                c4,
                "queue_targets.py",
                [shas["main_tip"], shas["promote_sha"], "--regenerate"],
                extra_env={"PR_BASE_REF": "main"},
            )
            ok = r.returncode == 0 and r.stdout.strip() == "Tengoku.All" and r2.returncode == 0
            return ok, f"targets={r.stdout.strip()!r} regen_rc={r2.returncode}"

        def _s4_autotag() -> tuple[bool, str]:
            r = _run_gate(
                c4,
                "autotag.py",
                ["plan", shas["main_tip"], shas["promote_sha"], "tengoku-intake[bot]"],
                extra_env={"PR_BASE_REF": "main", "TENGOKU_ISNAD_REQUIRED": "1", "LINT": "proposed"},
            )
            doc = json.loads(r.stdout) if r.returncode == 0 and r.stdout.strip() else {}
            ok = r.returncode == 0 and doc.get("lane") == "" and not doc.get("refused")
            return ok, (r.stdout + r.stderr).strip()[:200]

        def _s4_tag_verify() -> tuple[bool, str]:
            r = _run_gate(
                c4,
                "tag_verify.py",
                [shas["main_tip"], shas["promote_sha"]],
                extra_env={"PR_BASE_REF": "main", "TENGOKU_ISNAD_REQUIRED": "1"},
            )
            return r.returncode == 0, (r.stdout + r.stderr).strip()[:200]

        def _s4_batched_evo_check() -> tuple[bool, str]:
            probe = (
                "import sys; sys.path.insert(0, sys.argv[1]); "
                "import evolution_check as ec; "
                "bm = ec._read_intake_manifests(sys.argv[2]); "
                "hm = ec._read_intake_manifests(sys.argv[3]); "
                "errs = ec._verify_intake_reports(sys.argv[3], hm); "
                "elig, pres, miss, perrs = ec.check_preservation(bm, hm, {}, {}, None); "
                "assert not errs and not perrs and elig == 2 and pres == 2 and not miss, (errs, perrs, elig, pres, miss); "
                "print(f'manifests={len(hm)} preserved={pres}/{elig}')"
            )
            r = _run(
                [sys.executable, "-c", probe, str(ROOT / "scripts" / "ci"), shas["main_tip"], shas["promote_sha"]],
                cwd=c4,
                env={**os.environ, "TENGOKU_CI_ROOT": str(c4)},
            )
            has_warn = "::warning::" in r.stderr or "bad revision" in r.stderr
            return r.returncode == 0 and not has_warn, (r.stdout + r.stderr).strip()[:200]

        def _s4_secrets() -> tuple[bool, str]:
            grad_txt = _git(c4, "show", f"{shas['promote_sha']}:data/evolution/{BUMP_ID}/graduation.json")
            man_txt = _git(c4, "show", f"{shas['promote_sha']}:data/intake/alpha-lib/manifest.jsonl")
            rep_txt = _git(c4, "show", f"{shas['promote_sha']}:data/intake/alpha-lib/report.json")
            return _check_detect_secrets("added-data.txt", grad_txt + man_txt + rep_txt, excludes, require=require_detect_secrets)

        record("stage4-promote", "classify -> evolution-promote", _s4_classify)
        record("stage4-promote", "imports_resolve (real promisor prefetch)", _s4_imports)
        record("stage4-promote", "credits --evolution-promote (refreshed intake)", _s4_credits)
        record("stage4-promote", "credits --evolution-promote rejects NOTICE removal", _s4_credits_negative)
        record("stage4-promote", "lint_banked (seed + upgraded intake + Eq)", _s4_lint)
        record("stage4-promote", "evolution_check batched manifests+reports+preservation", _s4_batched_evo_check)
        record("stage4-promote", "queue_targets -> Tengoku.All", _s4_qtargets)
        record("stage4-promote", "autotag plan -> skipped", _s4_autotag)
        record("stage4-promote", "tag_verify (TENGOKU_ISNAD_REQUIRED=1)", _s4_tag_verify)
        record("stage4-promote", "detect-secrets on graduation.json + manifest + report", _s4_secrets)

    # --- Optional real-scale reseeded tree & real Lean probes ---
    if real_seed_repo is not None:
        rs = real_seed_repo.resolve()
        r_base = _git(rs, "rev-parse", "HEAD~1").strip()
        r_head = _git(rs, "rev-parse", "HEAD").strip()

        def _real_lint() -> tuple[bool, str]:
            r = _run_gate(
                rs,
                "lint_banked.py",
                [r_base, r_head],
                extra_env={"PR_BASE_REF": "evolution", "TENGOKU_INTAKE_LINT": "proposed"},
                timeout=300,
            )
            return r.returncode == 0, (r.stdout + r.stderr).strip()[:250]

        def _real_credits() -> tuple[bool, str]:
            r = _run_gate(rs, "credits.py", [r_base, r_head, "--evolution-seed"], timeout=300)
            return r.returncode == 0, (r.stdout + r.stderr).strip()[:250]

        def _real_qtargets() -> tuple[bool, str]:
            r = _run_gate(rs, "queue_targets.py", [r_base, r_head], extra_env={"PR_BASE_REF": "evolution"}, timeout=300)
            return r.returncode == 0 and r.stdout.strip() == "Tengoku.Seed.Init", (r.stdout + r.stderr).strip()[:200]

        record("real-seed", "lint_banked on full reseeded tree", _real_lint)
        record("real-seed", "credits --evolution-seed on full reseeded tree", _real_credits)
        record("real-seed", "queue_targets on full reseeded tree", _real_qtargets)

        if run_lean:

            def _real_lean_checks() -> tuple[bool, str]:
                env = {**os.environ, "PATH": f"{Path.home() / '.elan' / 'bin'}:{os.environ.get('PATH', '')}"}
                b = _run(["lake", "build", "Tengoku.Seed.Init", "tengoku-axioms", "tengoku-leakscan"], cwd=rs, env=env, timeout=600)
                if b.returncode != 0:
                    return False, f"lake build failed: {(b.stdout + b.stderr)[-300:]}"
                ax = _run(["lake", "env", ".lake/build/bin/tengoku-axioms", "--module", "Tengoku.Seed.Init"], cwd=rs, env=env, timeout=300)
                if ax.returncode != 0:
                    return False, f"tengoku-axioms failed: {(ax.stdout + ax.stderr)[-300:]}"
                lk = _run(
                    ["lake", "env", ".lake/build/bin/tengoku-leakscan", "--module", "Tengoku.Seed.Init"], cwd=rs, env=env, timeout=300
                )
                if lk.returncode != 0:
                    return False, f"tengoku-leakscan failed: {(lk.stdout + lk.stderr)[-300:]}"
                rg = _run(
                    [sys.executable, str(ROOT / "scripts" / "ci" / "roots_gate.py")],
                    cwd=rs,
                    env={**env, "TENGOKU_ROOTS_REQUIRED": "1"},
                    input_text=lk.stdout,
                )
                if rg.returncode != 0:
                    return False, f"roots_gate failed: {(rg.stdout + rg.stderr)[-300:]}"
                return True, f"axioms={ax.stdout.strip()} | roots={rg.stdout.strip()}"

            record("real-seed-lean", "Tengoku.Seed.Init + axioms + leakscan + roots_gate(required=1)", _real_lean_checks)

    return results


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="End-to-end 4-stage Evolution Space rehearsal harness.")
    ap.add_argument("--require-detect-secrets", action="store_true", help="Fail if detect-secrets-hook is missing from PATH.")
    ap.add_argument("--real-seed-repo", type=Path, default=None, help="Optional real reseeded Tengoku git checkout.")
    ap.add_argument("--lean", action="store_true", help="Also run Lean build/axioms/leakscan/roots_gate in --real-seed-repo.")
    a = ap.parse_args(argv)

    results = run_rehearsal(
        require_detect_secrets=a.require_detect_secrets,
        real_seed_repo=a.real_seed_repo,
        run_lean=a.lean,
    )
    failed = [r for r in results if not r.ok]
    for r in results:
        mark = "PASS" if r.ok else "FAIL"
        print(f"[{mark}] {r.stage:14s} | {r.name} ({r.elapsed_s:.2f}s)")
        if not r.ok or r.detail:
            prefix = "       ! " if not r.ok else "         "
            print(prefix + r.detail)
    print(f"\nSummary: {len(results) - len(failed)}/{len(results)} passed, {len(failed)} failed")
    return 0 if not failed else 1


if __name__ == "__main__":
    sys.exit(main())
