"""Comprehensive tests for Tengoku's protected Evolution Space gate (`scripts/ci/evolution_check.py`),
queue target wiring (`queue_targets.py`), classification (`classify.py`), and credits (`credits.py`)."""

from __future__ import annotations

import base64
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

CI = Path(__file__).resolve().parents[1]
TREE = CI.parents[1]
sys.path.insert(0, str(CI))
import evolution_check as ec  # noqa: E402

PARITY_REPORT_BYTES = json.dumps(
    {
        "schema": 1,
        "bump_id": "v4.37.1",
        "toolchain": "leanprover/lean4:v4.37.1",
        "all_passed": True,
        "tools_verified": sorted(ec.REQUIRED_PARITY_TOOLS),
    },
    sort_keys=True,
).encode("utf-8")
PARITY_SHA256 = hashlib.sha256(PARITY_REPORT_BYTES).hexdigest()

PARITY_PROOF = {
    "repo": "competemath/emissary-archangel",
    "run_id": 123456,
    "sha256": PARITY_SHA256,
    "toolchain": "leanprover/lean4:v4.37.1",
    "tools_verified": sorted(ec.REQUIRED_PARITY_TOOLS),
}

PARITY_ENV_JSON = json.dumps(
    {
        "run": {
            "conclusion": "success",
            "head_branch": "main",
            "path": ".github/workflows/evolution-preflight.yml",
            "display_title": "evolution-preflight v4.37.1 (leanprover/lean4:v4.37.1)",
        },
        "raw_b64": base64.b64encode(PARITY_REPORT_BYTES).decode("ascii"),
    }
)

IC_COMMIT = "e" * 40
IC_RUN_ID = 777888


def _make_ic_bundle(
    tg_tree: str,
    in_tree: str,
    tc: str = "leanprover/lean4:v4.37.1",
    *,
    commit: str = IC_COMMIT,
    conclusion: str = "success",
    head_branch: str = "main",
    wf_path: str = ".github/workflows/independent-check.yml",
    title: str | None = None,
    passed: bool = True,
    sorry: int = 0,
    non_standard: int = 0,
) -> tuple[dict, str]:
    rep_bytes = json.dumps(
        {
            "commit": commit,
            "toolchain": tc,
            "axiom_scan": {"passed": passed, "sorry": sorry, "non_standard": non_standard},
        },
        sort_keys=True,
    ).encode("utf-8")
    digest = hashlib.sha256(rep_bytes).hexdigest()
    ic_obj = {
        "mode": "independent-check",
        "verdict": "PASS",
        "sorry_axioms": 0,
        "non_standard_axioms": 0,
        "all_theorems": True,
        "run_id": IC_RUN_ID,
        "commit": commit,
        "report_sha256": digest,
    }
    env_json = json.dumps(
        {
            "run": {
                "conclusion": conclusion,
                "head_branch": head_branch,
                "path": wf_path,
                "display_title": title if title is not None else f"independent check of {commit}",
            },
            "raw_b64": base64.b64encode(rep_bytes).decode("ascii"),
            "commit_tengoku_tree_sha": tg_tree,
            "commit_intake_tree_sha": in_tree,
            "commit_toolchain": tc,
        }
    )
    return ic_obj, env_json


class EvoRepo:
    def __init__(self, libs: dict[str, tuple[str, list[str]]]):
        self.dir = Path(tempfile.mkdtemp(prefix="tg-evo-test-"))
        shutil.copytree(TREE / "schemas", self.dir / "schemas")
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.email", "t@t")
        self.git("config", "user.name", "t")
        self.write("lean-toolchain", "leanprover/lean4:v4.34.0-rc2\n")
        self.write("Tengoku.lean", "import Tengoku.Seed.Basic\n")
        self.write("Tengoku/Seed/Basic.lean", "theorem seed_ok : True := trivial\n")
        self.write("Tengoku/Core/Helper.lean", "-- Authors: Core Team\ntheorem core_ok : True := trivial\n")
        all_lines = ["import Tengoku"]
        corpora = {}
        for lib, (commit, thms) in libs.items():
            ns = "".join(w.capitalize() for w in lib.split("-"))
            all_lines.append(f"import Tengoku.{ns}")
            self.write(f"Tengoku/{ns}.lean", f"import Tengoku.{ns}.Mod\n")
            self.write(f"Tengoku/{ns}/Mod.lean", "-- Authors: Test\ntheorem ok : True := trivial\n")
            lines = [
                json.dumps(
                    {
                        "name": t,
                        "library": lib,
                        "toolchain": "leanprover/lean4:v4.34.0-rc2",
                        "source_url": f"https://github.com/example/{lib}/blob/{commit}/Mod.lean#L1",
                    }
                )
                for t in thms
            ]
            self.write(f"data/intake/{lib}/manifest.jsonl", "\n".join(lines) + "\n")
            corpora[lib] = {"repo": f"https://github.com/example/{lib}", "commit": commit}
        self.write("Tengoku/All.lean", "\n".join(all_lines) + "\n")
        self.write("schemas/sources.json", json.dumps({"allowed": [], "corpora": corpora}))
        self.commit("base")
        self.base_sha = self.git("rev-parse", "HEAD").strip()

    def cleanup(self) -> None:
        shutil.rmtree(self.dir, ignore_errors=True)

    def git(self, *a: str) -> str:
        return subprocess.run(["git", *a], cwd=self.dir, capture_output=True, text=True, check=True).stdout

    def write(self, rel: str, content: str) -> None:
        p = self.dir / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")

    def commit(self, msg: str) -> str:
        self.git("add", "-A")
        self.git("commit", "-q", "-m", msg + "\n\nSigned-off-by: t <t@t>")
        return self.git("rev-parse", "HEAD").strip()

    def gate(
        self,
        script: str,
        base: str,
        head: str,
        *extra_args: str,
        env: dict[str, str] | None = None,
    ) -> tuple[int, str]:
        full_env = {**os.environ, "TENGOKU_CI_ROOT": str(self.dir)}
        # Strip ambient CI env vars unless caller passes them explicitly
        for k in (
            "GITHUB_ACTIONS",
            "GITHUB_REPOSITORY",
            "PR_NUMBER",
            "PR_BASE_REF",
            "TENGOKU_PR_REVIEWS_JSON",
            "TENGOKU_PARITY_PROOF_JSON",
            "TENGOKU_INDEPENDENT_CHECK_JSON",
        ):
            full_env.pop(k, None)
        if env:
            full_env.update(env)
        r = subprocess.run(
            [sys.executable, str(CI / script), base, head, *extra_args],
            cwd=self.dir,
            capture_output=True,
            text=True,
            env=full_env,
        )
        return r.returncode, r.stdout + r.stderr


class TestEvolutionUnitCoverage(unittest.TestCase):
    """Direct in-process unit tests covering every helper, validation error path, and fail-closed guard."""

    def test_detect_evolution_class_and_allowed_paths_fail_closed(self) -> None:
        self.assertEqual(ec.detect_evolution_class([("A", "data/evolution/v4.37.1/seed.json")]), ("evolution-seed", "v4.37.1"))
        self.assertEqual(ec.detect_evolution_class([("A", "data/evolution/v4.37.1/graduation.json")]), ("evolution-promote", "v4.37.1"))
        # Mixed seed + graduation -> None
        self.assertEqual(
            ec.detect_evolution_class([("A", "data/evolution/v4.37.1/seed.json"), ("A", "data/evolution/v4.37.1/graduation.json")]),
            (None, None),
        )
        # Deleted marker ignored; invalid bump_id rejected
        self.assertEqual(ec.detect_evolution_class([("D", "data/evolution/v4.37.1/seed.json")]), (None, None))
        self.assertEqual(ec.detect_evolution_class([("A", "data/evolution/v4.10.0/seed.json")]), (None, None))

        # check_allowed_paths MUST fail closed when manifests missing or class unknown
        self.assertTrue(ec.check_allowed_paths("evolution-seed", "v4.37.1", [], None))  # type: ignore[arg-type]
        self.assertTrue(ec.check_allowed_paths("evolution-promote", "v4.37.1", [], {}, None))
        self.assertTrue(ec.check_allowed_paths("bogus", "v4.37.1", [], {}))

        # Promote rejects arbitrary Tengoku/<Ns> not backed by base/head intake manifests
        base_m = {"alpha-lib": ({"A.t1"}, set(), set())}
        self.assertTrue(ec.is_allowed_promote_path("Tengoku/AlphaLib/Mod.lean", "v4.37.1", {"AlphaLib"}))
        self.assertTrue(ec.is_allowed_promote_path("Tengoku/Seed/Basic.lean", "v4.37.1", {"AlphaLib"}))
        self.assertTrue(ec.is_allowed_promote_path("data/evolution/v4.37.1/graduation.json", "v4.37.1", {"AlphaLib"}))
        self.assertFalse(ec.is_allowed_promote_path("Tengoku/Core/Helper.lean", "v4.37.1", {"AlphaLib"}))
        self.assertFalse(ec.is_allowed_promote_path("Tengoku/Native/Foo.lean", "v4.37.1", {"Native"}))
        self.assertFalse(ec.is_allowed_promote_path("Tengoku/Studied/Foo.lean", "v4.37.1", {"Studied"}))
        self.assertFalse(ec.is_allowed_promote_path("data/trusted/forged.jsonl", "v4.37.1", {"AlphaLib"}))
        self.assertFalse(ec.is_allowed_promote_path("schemas/sources.json", "v4.37.1", {"AlphaLib"}))
        # Seed rejects modified seed.json (must be A) and deletion of non-intake Tengoku/Core
        seed_errs = ec.check_allowed_paths(
            "evolution-seed",
            "v4.37.1",
            [("M", "data/evolution/v4.37.1/seed.json"), ("D", "Tengoku/Core/Helper.lean")],
            base_manifests=base_m,
        )
        self.assertEqual(len(seed_errs), 2)

    def test_validate_parity_proof_and_live_verification_fail_closed(self) -> None:
        self.assertTrue(ec._validate_parity_proof("not-a-dict", "leanprover/lean4:v4.37.1", "p"))
        bad = {
            "repo": "evil/repo",
            "run_id": 0,
            "sha256": "short",
            "toolchain": "leanprover/lean4:v4.34.0-rc2",
            "tools_verified": "nope",
        }
        errs = ec._validate_parity_proof(bad, "leanprover/lean4:v4.37.1", "p")
        self.assertEqual(len(errs), 5)

        # Without CI context or fixture -> fail closed!
        with mock.patch.dict(os.environ, {}, clear=True):
            self.assertTrue(ec._fetch_verified_parity_proof(PARITY_PROOF, "v4.37.1", "leanprover/lean4:v4.37.1", "p"))

        # Malformed fixture JSON
        with mock.patch.dict(os.environ, {"TENGOKU_PARITY_PROOF_JSON": "{bad"}, clear=True):
            self.assertTrue(ec._fetch_verified_parity_proof(PARITY_PROOF, "v4.37.1", "leanprover/lean4:v4.37.1", "p"))

        # Test env-var hooks MUST be refused when GITHUB_ACTIONS is set!
        with mock.patch.dict(os.environ, {"GITHUB_ACTIONS": "true", "TENGOKU_PARITY_PROOF_JSON": PARITY_ENV_JSON}, clear=True):
            ci_errs = ec._fetch_verified_parity_proof(PARITY_PROOF, "v4.37.1", "leanprover/lean4:v4.37.1", "p")
            self.assertTrue(ci_errs and "forbidden in CI" in ci_errs[0])

        # Self-declared doc["sha256"] MUST NOT satisfy raw artifact bytes hash check, and unhashable tools_verified must not crash
        forged_rep = json.dumps(
            {
                "bump_id": "v4.36.0",
                "toolchain": "leanprover/lean4:v4.37.1",
                "all_passed": True,
                "sha256": PARITY_SHA256,
                "tools_verified": [{"unhashable": 1}],
            }
        ).encode("utf-8")
        forged_env = json.dumps(
            {
                "run": {
                    "conclusion": "success",
                    "head_branch": "main",
                    "path": ".github/workflows/evolution-preflight.yml",
                    "display_title": "evolution-preflight v4.36.0 (leanprover/lean4:v4.36.0)",
                },
                "raw_b64": base64.b64encode(forged_rep).decode("ascii"),
            }
        )
        with mock.patch.dict(os.environ, {"TENGOKU_PARITY_PROOF_JSON": forged_env}, clear=True):
            f_errs = ec._fetch_verified_parity_proof(PARITY_PROOF, "v4.37.1", "leanprover/lean4:v4.37.1", "p")
            self.assertTrue(any("sha256 mismatch" in e for e in f_errs))
            self.assertTrue(any("bump_id" in e for e in f_errs))
            self.assertTrue(any("malformed tools_verified" in e for e in f_errs))

        # Tampered artifact metadata (failed conclusion, wrong branch, wrong workflow, wrong sha, wrong toolchain, all_passed false, missing tool)
        bad_rep = json.dumps({"toolchain": "leanprover/lean4:v4.34.0-rc2", "all_passed": False, "tools_verified": ["frugal"]}).encode(
            "utf-8"
        )
        bad_env = json.dumps(
            {
                "run": {"conclusion": "failure", "head_branch": "evil", "path": ".github/workflows/other.yml"},
                "raw_b64": base64.b64encode(bad_rep).decode("ascii"),
            }
        )
        with mock.patch.dict(os.environ, {"TENGOKU_PARITY_PROOF_JSON": bad_env}, clear=True):
            errs = ec._fetch_verified_parity_proof(PARITY_PROOF, "v4.37.1", "leanprover/lean4:v4.37.1", "p")
            self.assertGreaterEqual(len(errs), 6)

    def test_verify_independent_check_live_fail_closed_and_tampering(self) -> None:
        tg = "1" * 40
        ins = "2" * 40
        self.assertTrue(ec._verify_independent_check("bad", "leanprover/lean4:v4.37.1", tg, ins, "ic"))
        bad_ic = {
            "mode": "x",
            "verdict": "FAIL",
            "sorry_axioms": 1,
            "non_standard_axioms": True,
            "all_theorems": False,
            "report_sha256": "x",
            "run_id": -1,
            "commit": "bad",
        }
        self.assertEqual(len(ec._verify_independent_check(bad_ic, "leanprover/lean4:v4.37.1", tg, ins, "ic")), 8)

        good_ic, good_env = _make_ic_bundle(tg, ins)
        # Hacktron CMO-FD-11: self-attested JSON with NO CI context MUST FAIL CLOSED!
        with mock.patch.dict(os.environ, {}, clear=True):
            errs = ec._verify_independent_check(good_ic, "leanprover/lean4:v4.37.1", tg, ins, "ic")
            self.assertTrue(errs and "fail-closed" in errs[0])

        # Test hook MUST be forbidden when GITHUB_ACTIONS is set!
        with mock.patch.dict(os.environ, {"GITHUB_ACTIONS": "true", "TENGOKU_INDEPENDENT_CHECK_JSON": good_env}, clear=True):
            ci_errs = ec._verify_independent_check(good_ic, "leanprover/lean4:v4.37.1", tg, ins, "ic")
            self.assertTrue(ci_errs and "forbidden in CI" in ci_errs[0])

        # Valid verified bundle passes
        with mock.patch.dict(os.environ, {"TENGOKU_INDEPENDENT_CHECK_JSON": good_env}, clear=True):
            self.assertEqual(ec._verify_independent_check(good_ic, "leanprover/lean4:v4.37.1", tg, ins, "ic"), [])

        # Forged digest / failed run / wrong branch / wrong workflow / wrong title / wrong trees / sorry > 0
        _, bad_env = _make_ic_bundle(
            "9" * 40,
            "8" * 40,
            tc="leanprover/lean4:v4.34.0-rc2",
            conclusion="failure",
            head_branch="evil",
            wf_path=".github/workflows/fake.yml",
            title="wrong title",
            passed=False,
        )
        with mock.patch.dict(os.environ, {"TENGOKU_INDEPENDENT_CHECK_JSON": bad_env}, clear=True):
            errs = ec._verify_independent_check(good_ic, "leanprover/lean4:v4.37.1", tg, ins, "ic")
            self.assertGreaterEqual(len(errs), 8)

        # Malformed JSON in TENGOKU_INDEPENDENT_CHECK_JSON fails closed
        with mock.patch.dict(os.environ, {"TENGOKU_INDEPENDENT_CHECK_JSON": "{bad"}, clear=True):
            self.assertTrue(ec._verify_independent_check(good_ic, "leanprover/lean4:v4.37.1", tg, ins, "ic"))

        # Sorry > 0 inside axiom_scan even when passed=True fails
        ic_s, env_s = _make_ic_bundle(tg, ins, passed=True, sorry=2)
        with mock.patch.dict(os.environ, {"TENGOKU_INDEPENDENT_CHECK_JSON": env_s}, clear=True):
            errs = ec._verify_independent_check(ic_s, "leanprover/lean4:v4.37.1", tg, ins, "ic")
            self.assertTrue(any("sorry=2" in e for e in errs))

    def test_verify_override_review_edge_cases_fail_closed(self) -> None:
        head = "a" * 40
        # Missing submitted_at on state-changing review by approver -> fail closed!
        ok, msg = ec.verify_override_review(
            [{"state": "CHANGES_REQUESTED", "commit_id": head, "user": {"login": ec.OVERRIDE_APPROVER}, "body": "wait"}],
            ec.OVERRIDE_APPROVER,
            head,
            "v4.37.1",
        )
        self.assertFalse(ok)
        self.assertIn("submitted_at", msg)

        # Invalid review id (string instead of int) -> fail closed (no ValueError crash!)
        ok, msg = ec.verify_override_review(
            [
                {
                    "id": "not-an-int",
                    "submitted_at": "2026-12-26T10:00:00Z",
                    "state": "APPROVED",
                    "commit_id": head,
                    "user": {"login": ec.OVERRIDE_APPROVER},
                    "body": "evolution-override: v4.37.1",
                }
            ],
            ec.OVERRIDE_APPROVER,
            head,
            "v4.37.1",
        )
        self.assertFalse(ok)
        self.assertIn("invalid review id", msg)

        # Wrong bump_id and non-APPROVED review state
        ok, msg = ec.verify_override_review(
            [
                {
                    "id": 1,
                    "submitted_at": "2026-12-26T10:00:00Z",
                    "state": "COMMENTED",
                    "commit_id": head,
                    "user": {"login": ec.OVERRIDE_APPROVER},
                    "body": "evolution-override: v4.37.1",
                }
            ],
            ec.OVERRIDE_APPROVER,
            head,
            "v4.37.1",
        )
        self.assertFalse(ok)
        self.assertIn("not APPROVED", msg)

        ok, msg = ec.verify_override_review(
            [
                {
                    "id": 2,
                    "submitted_at": "2026-12-26T10:00:00Z",
                    "state": "APPROVED",
                    "commit_id": head,
                    "user": {"login": ec.OVERRIDE_APPROVER},
                    "body": "evolution-override: v4.36.0",
                }
            ],
            ec.OVERRIDE_APPROVER,
            head,
            "v4.37.1",
        )
        self.assertFalse(ok)
        self.assertIn("v4.36.0", msg)

        # Empty reviews list -> fail closed
        ok, _ = ec.verify_override_review([], ec.OVERRIDE_APPROVER, head, "v4.37.1")
        self.assertFalse(ok)

    def test_check_preservation_validation_errors(self) -> None:
        base_m = {"alpha-lib": ({"A.t1"}, {"leanprover/lean4:v4.34.0-rc2"}, {"1" * 40})}
        head_m = {"alpha-lib": ({"A.t1"}, {"leanprover/lean4:v4.37.1"}, {"1" * 40})}
        _, _, _, errs = ec.check_preservation(base_m, head_m, {}, {}, {"schema": 2})
        self.assertTrue(errs)
        _, _, _, errs = ec.check_preservation(base_m, head_m, {}, {}, {"schema": 1, "libraries": []})
        self.assertTrue(errs)
        _, _, _, errs = ec.check_preservation(
            base_m,
            head_m,
            {},
            {},
            {
                "schema": 1,
                "libraries": {
                    "BAD KEY": {},
                    "alpha-lib": "not-obj",
                    "beta-lib": {"old_commit": "short", "new_commit": "short", "reason": "valid reason long enough"},
                    "gamma-lib": {"old_commit": "1" * 40, "new_commit": "1" * 40, "reason": "same commit must fail"},
                    "delta-lib": {"old_commit": "1" * 40, "new_commit": "2" * 40, "reason": "short"},
                    "eps-lib": {"old_commit": "9" * 40, "new_commit": "2" * 40, "reason": "old commit not in base tree"},
                },
            },
        )
        self.assertEqual(len(errs), 6)

        # Library with 0 theorems at head cannot be excluded via upstream-updates
        _, _, _, errs = ec.check_preservation(
            base_m,
            {"alpha-lib": (set(), {"leanprover/lean4:v4.37.1"}, {"2" * 40})},
            {},
            {},
            {
                "schema": 1,
                "libraries": {
                    "alpha-lib": {"old_commit": "1" * 40, "new_commit": "2" * 40, "reason": "deleted library cannot be excluded"}
                },
            },
        )
        self.assertTrue(any("0 theorems" in e for e in errs))

    def test_mocked_live_gh_api_paths_and_schema_error_branches(self) -> None:
        tg = "1" * 40
        ins = "2" * 40
        ic_obj, _ = _make_ic_bundle(tg, ins)
        rep_bytes = json.dumps(
            {"commit": IC_COMMIT, "toolchain": "leanprover/lean4:v4.37.1", "axiom_scan": {"passed": True, "sorry": 0, "non_standard": 0}},
            sort_keys=True,
        ).encode("utf-8")

        def fake_gh(cmd: list[str], **_kw: object) -> subprocess.CompletedProcess[str]:
            if cmd[:2] == ["gh", "api"] and "emissary-archangel" in cmd[2]:
                return subprocess.CompletedProcess(
                    cmd,
                    0,
                    stdout=json.dumps(
                        {
                            "conclusion": "success",
                            "head_branch": "main",
                            "path": ".github/workflows/evolution-preflight.yml",
                            "display_title": "evolution-preflight v4.37.1 (leanprover/lean4:v4.37.1)",
                        }
                    ),
                    stderr="",
                )
            if cmd[:2] == ["gh", "api"] and "/actions/runs/" in cmd[2]:
                return subprocess.CompletedProcess(
                    cmd,
                    0,
                    stdout=json.dumps(
                        {
                            "conclusion": "success",
                            "head_branch": "main",
                            "path": ".github/workflows/independent-check.yml",
                            "display_title": f"independent check of {IC_COMMIT}",
                        }
                    ),
                    stderr="",
                )
            if cmd[:2] == ["gh", "api"] and "/reviews" in cmd[2]:
                return subprocess.CompletedProcess(cmd, 0, stdout='{"state":"APPROVED"}\n', stderr="")
            if cmd[:3] == ["gh", "run", "download"]:
                out_dir = Path(cmd[cmd.index("-D") + 1])
                art = cmd[cmd.index("-n") + 1]
                if art.startswith("feature-parity-"):
                    (out_dir / f"{art}.json").write_bytes(PARITY_REPORT_BYTES)
                else:
                    (out_dir / "independent-check.json").write_bytes(rep_bytes)
                return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")
            return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": "competemath/tengoku", "PR_NUMBER": "1059"}, clear=True),
            mock.patch.object(ec.subprocess, "run", side_effect=fake_gh),
            mock.patch.object(
                ec, "run", side_effect=lambda *a, **_k: tg if ":Tengoku" in a[-1] else ins if ":data/intake" in a[-1] else ""
            ),
            mock.patch.object(ec, "blob", return_value=b"leanprover/lean4:v4.37.1\n"),
        ):
            self.assertEqual(ec._fetch_verified_parity_proof(PARITY_PROOF, "v4.37.1", "leanprover/lean4:v4.37.1", "p"), [])
            self.assertEqual(ec._verify_independent_check(ic_obj, "leanprover/lean4:v4.37.1", tg, ins, "ic"), [])
            self.assertEqual(ec._fetch_pr_reviews(), [{"state": "APPROVED"}])

        def fake_gh_fail(cmd: list[str], **_kw: object) -> subprocess.CompletedProcess[str]:
            return subprocess.CompletedProcess(cmd, 1, stdout="", stderr="HTTP 404")

        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": "competemath/tengoku"}, clear=True),
            mock.patch.object(ec.subprocess, "run", side_effect=fake_gh_fail),
        ):
            self.assertTrue(ec._fetch_verified_parity_proof(PARITY_PROOF, "v4.37.1", "leanprover/lean4:v4.37.1", "p"))
            self.assertTrue(ec._verify_independent_check(ic_obj, "leanprover/lean4:v4.37.1", tg, ins, "ic"))

        self.assertFalse(ec.is_evolution_seed("a", "--staged"))
        self.assertFalse(ec.is_evolution_promote("a", "--staged"))
        with self.assertRaises(SystemExit):
            ec.main([])


class TestEvolutionSeed(unittest.TestCase):
    def test_seed_classify_queue_credits_and_allowlist(self) -> None:
        r = EvoRepo({"alpha-lib": ("1" * 40, ["A.t1", "A.t2"])})
        self.addCleanup(r.cleanup)
        r.git("checkout", "-q", "-b", "seed-pr")
        r.write("lean-toolchain", "leanprover/lean4:v4.37.1\n")
        r.write("Tengoku/Seed/Basic.lean", "theorem seed_v4371 : True := trivial\n")
        r.write("Tengoku/All.lean", "import Tengoku\n")
        r.git("rm", "-rfq", "Tengoku/AlphaLib", "Tengoku/AlphaLib.lean", "data/intake/alpha-lib")
        r.write(
            "data/evolution/v4.37.1/seed.json",
            json.dumps(
                {
                    "schema": 1,
                    "bump_id": "v4.37.1",
                    "base_commit": r.base_sha,
                    "base_toolchain": "leanprover/lean4:v4.34.0-rc2",
                    "target_toolchain": "leanprover/lean4:v4.37.1",
                    "target_mathlib": "v4.37.1",
                    "baseline_intake_counts": {"alpha-lib": 2},
                    "feature_parity_proof": PARITY_PROOF,
                }
            ),
        )
        head = r.commit("seed v4.37.1")

        # classify.py identifies evolution-seed
        rc_c, out_c = r.gate("classify.py", r.base_sha, head)
        self.assertEqual(rc_c, 0, out_c)
        self.assertIn("class=evolution-seed", out_c)

        # queue_targets.py emits Tengoku.Seed (no skipping!) and succeeds on --regenerate
        rc_q, out_q = r.gate("queue_targets.py", r.base_sha, head)
        self.assertEqual(rc_q, 0, out_q)
        self.assertEqual(out_q.strip(), "Tengoku.Seed")
        rc_qr, _ = r.gate("queue_targets.py", r.base_sha, head, "--regenerate")
        self.assertEqual(rc_qr, 0)

        # credits.py allows clearing the intake bundle backed by deleted manifest
        rc_cr, out_cr = r.gate("credits.py", r.base_sha, head, "--evolution-seed")
        self.assertEqual(rc_cr, 0, out_cr)

        # Blocked on main!
        rc, out = r.gate("evolution_check.py", r.base_sha, head, env={"PR_BASE_REF": "main", "TENGOKU_PARITY_PROOF_JSON": PARITY_ENV_JSON})
        self.assertEqual(rc, 1)
        self.assertIn("NEVER main", out)

        # Allowed on evolution/v4.37.1 with verified parity proof!
        rc, out = r.gate(
            "evolution_check.py",
            r.base_sha,
            head,
            env={"PR_BASE_REF": "evolution/v4.37.1", "TENGOKU_PARITY_PROOF_JSON": PARITY_ENV_JSON},
        )
        self.assertEqual(rc, 0, out)
        self.assertIn("evolution-seed ok", out)

        # Under-reporting baseline_intake_counts is caught immediately
        r.write(
            "data/evolution/v4.37.1/seed.json",
            json.dumps(
                {
                    "schema": 1,
                    "bump_id": "v4.37.1",
                    "base_commit": r.base_sha,
                    "base_toolchain": "leanprover/lean4:v4.34.0-rc2",
                    "target_toolchain": "leanprover/lean4:v4.37.1",
                    "target_mathlib": "v4.37.1",
                    "baseline_intake_counts": {"alpha-lib": 1},
                    "feature_parity_proof": PARITY_PROOF,
                }
            ),
        )
        bad_head = r.commit("cheat denominator")
        rc, out = r.gate(
            "evolution_check.py",
            r.base_sha,
            bad_head,
            env={"PR_BASE_REF": "evolution/v4.37.1", "TENGOKU_PARITY_PROOF_JSON": PARITY_ENV_JSON},
        )
        self.assertEqual(rc, 1)
        self.assertIn("baseline_intake_counts", out)

        # Seed deleting non-intake namespace Tengoku/Core/Helper.lean is blocked by evolution_check, queue_targets, AND credits
        r.git("checkout", "-q", head)
        r.git("rm", "-q", "Tengoku/Core/Helper.lean")
        core_del = r.commit("delete non-intake Core")
        rc, out = r.gate(
            "evolution_check.py",
            r.base_sha,
            core_del,
            env={"PR_BASE_REF": "evolution/v4.37.1", "TENGOKU_PARITY_PROOF_JSON": PARITY_ENV_JSON},
        )
        self.assertEqual(rc, 1)
        self.assertIn("Tengoku/Core/Helper.lean", out)
        rc_q, out_q = r.gate("queue_targets.py", r.base_sha, core_del)
        self.assertEqual(rc_q, 1)
        self.assertIn("disallowed paths", out_q)
        rc_cr, out_cr = r.gate("credits.py", r.base_sha, core_del, "--evolution-seed")
        self.assertEqual(rc_cr, 1)
        self.assertIn("Tengoku/Core/Helper.lean", out_cr)


class TestEvolutionPromote(unittest.TestCase):
    def _build_promote_repo(self, n_theorems: int, drop_count: int, extra_lib_updated: bool = False) -> tuple[EvoRepo, str, str]:
        libs = {"alpha-lib": ("1" * 40, [f"A.t{i}" for i in range(n_theorems)])}
        if extra_lib_updated:
            libs["beta-lib"] = ("2" * 40, ["B.old1", "B.old2", "B.old3"])
        r = EvoRepo(libs)
        r.git("checkout", "-q", "-b", "evo-promote")
        r.write("lean-toolchain", "leanprover/lean4:v4.37.1\n")
        kept = [f"A.t{i}" for i in range(n_theorems - drop_count)]
        r.write(
            "data/intake/alpha-lib/manifest.jsonl",
            "\n".join(
                json.dumps(
                    {
                        "name": t,
                        "library": "alpha-lib",
                        "toolchain": "leanprover/lean4:v4.37.1",
                        "source_url": f"https://github.com/example/alpha-lib/blob/{'1' * 40}/Mod.lean#L1",
                    }
                )
                for t in kept
            )
            + "\n",
        )
        if extra_lib_updated:
            new_c = "3" * 40
            r.write(
                "data/intake/beta-lib/manifest.jsonl",
                json.dumps(
                    {
                        "name": "B.brand_new",
                        "library": "beta-lib",
                        "toolchain": "leanprover/lean4:v4.37.1",
                        "source_url": f"https://github.com/example/beta-lib/blob/{new_c}/Mod.lean#L1",
                    }
                )
                + "\n",
            )
            r.write(
                "data/evolution/v4.37.1/upstream-updates.json",
                json.dumps(
                    {
                        "schema": 1,
                        "libraries": {
                            "beta-lib": {
                                "old_commit": "2" * 40,
                                "new_commit": new_c,
                                "reason": "Updated beta-lib upstream commit to native v4.37.1 release.",
                            }
                        },
                    }
                ),
            )
        tmp_head = r.commit("stage trees")
        tg_tree = r.git("rev-parse", f"{tmp_head}:Tengoku").strip()
        in_tree = r.git("rev-parse", f"{tmp_head}:data/intake").strip()
        ic_obj, ic_env = _make_ic_bundle(tg_tree, in_tree)
        r.write(
            "data/evolution/v4.37.1/graduation.json",
            json.dumps(
                {
                    "schema": 1,
                    "bump_id": "v4.37.1",
                    "evolution_branch": "evolution/v4.37.1",
                    "base_commit": r.base_sha,
                    "target_toolchain": "leanprover/lean4:v4.37.1",
                    "tengoku_tree_sha": tg_tree,
                    "data_intake_tree_sha": in_tree,
                    "feature_parity_proof": PARITY_PROOF,
                    "independent_check": ic_obj,
                }
            ),
        )
        head = r.commit("add graduation")
        return r, head, ic_env

    def test_exact_99_99_boundary_classify_and_queue_targets(self) -> None:
        r_ok, h_ok, ic_env = self._build_promote_repo(10000, drop_count=1)
        self.addCleanup(r_ok.cleanup)
        # classify.py -> evolution-promote; queue_targets.py -> Tengoku.All (never skips build!)
        rc_c, out_c = r_ok.gate("classify.py", r_ok.base_sha, h_ok)
        self.assertEqual(rc_c, 0, out_c)
        self.assertIn("class=evolution-promote", out_c)
        rc_q, out_q = r_ok.gate("queue_targets.py", r_ok.base_sha, h_ok)
        self.assertEqual(rc_q, 0, out_q)
        self.assertEqual(out_q.strip(), "Tengoku.All")

        # 9999/10000 = 99.99% exact -> PASS with verified parity + independent check
        rc, out = r_ok.gate(
            "evolution_check.py",
            r_ok.base_sha,
            h_ok,
            env={"PR_BASE_REF": "main", "TENGOKU_PARITY_PROOF_JSON": PARITY_ENV_JSON, "TENGOKU_INDEPENDENT_CHECK_JSON": ic_env},
        )
        self.assertEqual(rc, 0, out)
        self.assertIn("99.9900%", out)

        # Hacktron CMO-FD-11 regression: forged/unverified independent_check without real run/artifact MUST FAIL!
        rc_forged, out_forged = r_ok.gate(
            "evolution_check.py",
            r_ok.base_sha,
            h_ok,
            env={"PR_BASE_REF": "main", "TENGOKU_PARITY_PROOF_JSON": PARITY_ENV_JSON},
        )
        self.assertEqual(rc_forged, 1)
        self.assertIn("cannot verify independent_check", out_forged)

        # 9998/10000 = 99.98% -> FAIL without override
        r_fail, h_fail, ic_env_f = self._build_promote_repo(10000, drop_count=2)
        self.addCleanup(r_fail.cleanup)
        rc, out = r_fail.gate(
            "evolution_check.py",
            r_fail.base_sha,
            h_fail,
            env={"PR_BASE_REF": "main", "TENGOKU_PARITY_PROOF_JSON": PARITY_ENV_JSON, "TENGOKU_INDEPENDENT_CHECK_JSON": ic_env_f},
        )
        self.assertEqual(rc, 1)
        self.assertIn("preservation floor failed", out)

    def test_upstream_updated_library_excluded_from_denominator(self) -> None:
        r, head, ic_env = self._build_promote_repo(10000, drop_count=0, extra_lib_updated=True)
        self.addCleanup(r.cleanup)
        rc, out = r.gate(
            "evolution_check.py",
            r.base_sha,
            head,
            env={"PR_BASE_REF": "main", "TENGOKU_PARITY_PROOF_JSON": PARITY_ENV_JSON, "TENGOKU_INDEPENDENT_CHECK_JSON": ic_env},
        )
        self.assertEqual(rc, 0, out)
        self.assertIn("10000/10000", out)

    def test_override_requires_mikaelbashir14096545_active_head_review(self) -> None:
        r, _, ic_env = self._build_promote_repo(10000, drop_count=5)
        self.addCleanup(r.cleanup)
        r.write(
            "data/evolution/v4.37.1/override.json",
            json.dumps(
                {
                    "schema": 1,
                    "bump_id": "v4.37.1",
                    "approved_by": "mikaelbashir14096545",
                    "approved_floor_bps": 9990,
                    "max_missing_theorems": 5,
                    "reason": "Manual review verified the 5 missing lemmas are superseded by Mathlib v4.37.1.",
                }
            ),
        )
        head = r.commit("add override")
        base_env = {
            "PR_BASE_REF": "main",
            "HEAD_SHA": head,
            "TENGOKU_PARITY_PROOF_JSON": PARITY_ENV_JSON,
            "TENGOKU_INDEPENDENT_CHECK_JSON": ic_env,
        }

        # Main account review CANNOT satisfy override!
        wrong_reviews = json.dumps(
            [
                {
                    "id": 1,
                    "submitted_at": "2026-12-26T10:00:00Z",
                    "state": "APPROVED",
                    "commit_id": head,
                    "user": {"login": "mikael-bashir"},
                    "body": "evolution-override: v4.37.1",
                }
            ]
        )
        rc, out = r.gate("evolution_check.py", r.base_sha, head, env={**base_env, "TENGOKU_PR_REVIEWS_JSON": wrong_reviews})
        self.assertEqual(rc, 1)
        self.assertIn("not mikaelbashir14096545", out)

        # Stale commit review CANNOT satisfy override!
        stale_reviews = json.dumps(
            [
                {
                    "id": 2,
                    "submitted_at": "2026-12-26T10:00:00Z",
                    "state": "APPROVED",
                    "commit_id": "0" * 40,
                    "user": {"login": "mikaelbashir14096545"},
                    "body": "evolution-override: v4.37.1",
                }
            ]
        )
        rc, out = r.gate("evolution_check.py", r.base_sha, head, env={**base_env, "TENGOKU_PR_REVIEWS_JSON": stale_reviews})
        self.assertEqual(rc, 1)
        self.assertIn("a push voids it", out)

        # Missing PR review context MUST fail closed!
        rc, out = r.gate("evolution_check.py", r.base_sha, head, env=base_env)
        self.assertEqual(rc, 1)
        self.assertIn("PR context", out)

        # Later CHANGES_REQUESTED invalidates an earlier APPROVED override!
        revoked_reviews = json.dumps(
            [
                {
                    "id": 1,
                    "submitted_at": "2026-12-26T10:00:00Z",
                    "state": "APPROVED",
                    "commit_id": head,
                    "user": {"login": "mikaelbashir14096545"},
                    "body": "evolution-override: v4.37.1",
                },
                {
                    "id": 2,
                    "submitted_at": "2026-12-26T11:00:00Z",
                    "state": "CHANGES_REQUESTED",
                    "commit_id": head,
                    "user": {"login": "mikaelbashir14096545"},
                    "body": "Hold on.",
                },
            ]
        )
        rc, out = r.gate("evolution_check.py", r.base_sha, head, env={**base_env, "TENGOKU_PR_REVIEWS_JSON": revoked_reviews})
        self.assertEqual(rc, 1)
        self.assertIn("CHANGES_REQUESTED", out)

        # Exact HEAD APPROVED review by mikaelbashir14096545 -> PASS!
        good_reviews = json.dumps(
            [
                {
                    "id": 3,
                    "submitted_at": "2026-12-26T12:00:00Z",
                    "state": "APPROVED",
                    "commit_id": head,
                    "user": {"login": "mikaelbashir14096545"},
                    "body": "evolution-override: v4.37.1",
                }
            ]
        )
        rc, out = r.gate("evolution_check.py", r.base_sha, head, env={**base_env, "TENGOKU_PR_REVIEWS_JSON": good_reviews})
        self.assertEqual(rc, 0, out)
        self.assertIn("WAIVED by mikaelbashir14096545", out)

    def test_promote_blocks_trusted_schema_and_non_intake_namespace_smuggling(self) -> None:
        r, _, ic_env = self._build_promote_repo(10, drop_count=0)
        self.addCleanup(r.cleanup)
        r.write("data/trusted/forged.jsonl", '{"not_a_valid_record": true}\n')
        r.write("schemas/unrelated.json", '{"unrelated": true}\n')
        r.write("Tengoku/Backdoor/Evil.lean", "theorem evil : True := trivial\n")
        head = r.commit("smuggle trusted schema and non-intake namespace")

        rc, out = r.gate(
            "evolution_check.py",
            r.base_sha,
            head,
            env={"PR_BASE_REF": "main", "TENGOKU_PARITY_PROOF_JSON": PARITY_ENV_JSON, "TENGOKU_INDEPENDENT_CHECK_JSON": ic_env},
        )
        self.assertEqual(rc, 1)
        self.assertIn("data/trusted/forged.jsonl", out)
        self.assertIn("schemas/unrelated.json", out)
        self.assertIn("Tengoku/Backdoor/Evil.lean", out)

        rc_q, out_q = r.gate("queue_targets.py", r.base_sha, head)
        self.assertEqual(rc_q, 1)
        self.assertIn("disallowed paths", out_q)

    def test_promote_fail_closed_base_ref_tree_binding_parity_and_credits(self) -> None:
        r, head, ic_env = self._build_promote_repo(10, drop_count=0)
        self.addCleanup(r.cleanup)
        base_env = {"PR_BASE_REF": "main", "TENGOKU_PARITY_PROOF_JSON": PARITY_ENV_JSON, "TENGOKU_INDEPENDENT_CHECK_JSON": ic_env}

        # Unset PR_BASE_REF MUST fail closed
        rc, out = r.gate("evolution_check.py", r.base_sha, head, env={**base_env, "PR_BASE_REF": ""})
        self.assertEqual(rc, 1)
        self.assertIn("must target 'main' exactly", out)

        # Missing frugal in parity proof MUST fail
        grad = json.loads((r.dir / "data/evolution/v4.37.1/graduation.json").read_text(encoding="utf-8"))
        bad_p = json.loads(json.dumps(grad))
        bad_p["feature_parity_proof"]["tools_verified"] = sorted(ec.REQUIRED_PARITY_TOOLS - {"frugal"})
        r.write("data/evolution/v4.37.1/graduation.json", json.dumps(bad_p))
        h_p = r.commit("drop frugal")
        rc, out = r.gate("evolution_check.py", r.base_sha, h_p, env=base_env)
        self.assertEqual(rc, 1)
        self.assertIn("frugal", out)

        # Wrong tengoku_tree_sha MUST fail
        r.write("data/evolution/v4.37.1/graduation.json", json.dumps({**grad, "tengoku_tree_sha": "f" * 40}))
        h_t = r.commit("bad tree sha")
        rc, out = r.gate("evolution_check.py", r.base_sha, h_t, env=base_env)
        self.assertEqual(rc, 1)
        self.assertIn("tengoku_tree_sha", out)

        # Credits MUST catch stripped Authors: on modified intake file AND deleted non-intake file on promote
        r.write("data/evolution/v4.37.1/graduation.json", json.dumps(grad))
        r.write("Tengoku/AlphaLib/Mod.lean", "theorem ok : True := trivial\n")
        r.git("rm", "-q", "Tengoku/Core/Helper.lean")
        h_cr = r.commit("strip credit and delete core on promote")
        rc_cr, out_cr = r.gate("credits.py", r.base_sha, h_cr, "--evolution-promote")
        self.assertEqual(rc_cr, 1)
        self.assertIn("Tengoku/AlphaLib/Mod.lean", out_cr)
        self.assertIn("Tengoku/Core/Helper.lean", out_cr)


if __name__ == "__main__":
    unittest.main()
