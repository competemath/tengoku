"""Tests for Tengoku's protected Evolution Space gate (`scripts/ci/evolution_check.py`)."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

CI = Path(__file__).resolve().parents[1]
TREE = CI.parents[1]
sys.path.insert(0, str(CI))
import evolution_check as ec  # noqa: E402

PARITY_PROOF = {
    "repo": "competemath/emissary-archangel",
    "run_id": 123456,
    "sha256": "a" * 64,
    "toolchain": "leanprover/lean4:v4.37.1",
    "tools_verified": sorted(ec.REQUIRED_PARITY_TOOLS),
}

IND_CHECK = {
    "mode": "splitcheck",
    "verdict": "PASS",
    "sorry_axioms": 0,
    "non_standard_axioms": 0,
    "all_theorems": True,
    "report_sha256": "b" * 64,
}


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

    def gate(self, script: str, base: str, head: str, env: dict[str, str] | None = None) -> tuple[int, str]:
        r = subprocess.run(
            [sys.executable, str(CI / script), base, head],
            cwd=self.dir,
            capture_output=True,
            text=True,
            env={**os.environ, "TENGOKU_CI_ROOT": str(self.dir), **(env or {})},
        )
        return r.returncode, r.stdout + r.stderr


class TestEvolutionSeed(unittest.TestCase):
    def test_seed_allowed_on_evolution_branch_and_blocked_on_main(self) -> None:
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

        # Blocked on main!
        rc, out = r.gate("evolution_check.py", r.base_sha, head, env={"PR_BASE_REF": "main"})
        self.assertEqual(rc, 1)
        self.assertIn("NEVER main", out)

        # Allowed on evolution/v4.37.1!
        rc, out = r.gate("evolution_check.py", r.base_sha, head, env={"PR_BASE_REF": "evolution/v4.37.1"})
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
        rc, out = r.gate("evolution_check.py", r.base_sha, bad_head, env={"PR_BASE_REF": "evolution/v4.37.1"})
        self.assertEqual(rc, 1)
        self.assertIn("baseline_intake_counts", out)

        # Seed touching scripts/ or .github/ is rejected by both evolution_check and queue_targets
        r.git("checkout", "-q", head)
        r.write("scripts/ci/evil.py", "print('pwn')\n")
        evil_head = r.commit("seed touches scripts")
        rc, out = r.gate("evolution_check.py", r.base_sha, evil_head, env={"PR_BASE_REF": "evolution/v4.37.1"})
        self.assertEqual(rc, 1)
        self.assertIn("not allowed in an evolution-seed PR", out)
        rc_q, out_q = r.gate("queue_targets.py", r.base_sha, evil_head)
        self.assertEqual(rc_q, 1)
        self.assertIn("disallowed paths", out_q)


class TestEvolutionPromote(unittest.TestCase):
    def _build_promote_repo(self, n_theorems: int, drop_count: int, extra_lib_updated: bool = False) -> tuple[EvoRepo, str]:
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
        # First commit to compute exact tree SHAs for Tengoku/ and data/intake/
        tmp_head = r.commit("stage trees")
        tg_tree = r.git("rev-parse", f"{tmp_head}:Tengoku").strip()
        in_tree = r.git("rev-parse", f"{tmp_head}:data/intake").strip()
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
                    "independent_check": IND_CHECK,
                }
            ),
        )
        head = r.commit("add graduation")
        return r, head

    def test_exact_99_99_boundary_math(self) -> None:
        # 10,000 theorems, 1 dropped -> 9999/10000 = 99.99% exact -> PASS
        r_ok, h_ok = self._build_promote_repo(10000, drop_count=1)
        self.addCleanup(r_ok.cleanup)
        rc, out = r_ok.gate("evolution_check.py", r_ok.base_sha, h_ok, env={"PR_BASE_REF": "main"})
        self.assertEqual(rc, 0, out)
        self.assertIn("99.9900%", out)

        # 10,000 theorems, 2 dropped -> 9998/10000 = 99.98% -> FAIL without override
        r_fail, h_fail = self._build_promote_repo(10000, drop_count=2)
        self.addCleanup(r_fail.cleanup)
        rc, out = r_fail.gate("evolution_check.py", r_fail.base_sha, h_fail, env={"PR_BASE_REF": "main"})
        self.assertEqual(rc, 1)
        self.assertIn("preservation floor failed", out)

    def test_upstream_updated_library_excluded_from_denominator(self) -> None:
        # alpha-lib keeps 10000/10000; beta-lib updated upstream and renamed all 3 theorems -> PASS!
        r, head = self._build_promote_repo(10000, drop_count=0, extra_lib_updated=True)
        self.addCleanup(r.cleanup)
        rc, out = r.gate("evolution_check.py", r.base_sha, head, env={"PR_BASE_REF": "main"})
        self.assertEqual(rc, 0, out)
        self.assertIn("10000/10000", out)

    def test_override_requires_mikaelbashir14096545_exact_head_review(self) -> None:
        r, _ = self._build_promote_repo(10000, drop_count=5)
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

        # Main account review CANNOT satisfy override!
        wrong_reviews = json.dumps(
            [{"state": "APPROVED", "commit_id": head, "user": {"login": "mikael-bashir"}, "body": "evolution-override: v4.37.1"}]
        )
        rc, out = r.gate(
            "evolution_check.py",
            r.base_sha,
            head,
            env={"PR_BASE_REF": "main", "HEAD_SHA": head, "TENGOKU_PR_REVIEWS_JSON": wrong_reviews},
        )
        self.assertEqual(rc, 1)
        self.assertIn("not mikaelbashir14096545", out)

        # Stale commit review by mikaelbashir14096545 CANNOT satisfy override!
        stale_reviews = json.dumps(
            [{"state": "APPROVED", "commit_id": "0" * 40, "user": {"login": "mikaelbashir14096545"}, "body": "evolution-override: v4.37.1"}]
        )
        rc, out = r.gate(
            "evolution_check.py",
            r.base_sha,
            head,
            env={"PR_BASE_REF": "main", "HEAD_SHA": head, "TENGOKU_PR_REVIEWS_JSON": stale_reviews},
        )
        self.assertEqual(rc, 1)
        self.assertIn("a push voids it", out)

        # Missing PR review context MUST fail closed (never accept override.json without review verification)
        clean_env = {"PR_BASE_REF": "main", "HEAD_SHA": head, "PR_NUMBER": "", "GITHUB_REPOSITORY": "", "TENGOKU_PR_REVIEWS_JSON": ""}
        rc, out = r.gate("evolution_check.py", r.base_sha, head, env=clean_env)
        self.assertEqual(rc, 1)
        self.assertIn("PR context", out)

        # Later CHANGES_REQUESTED by mikaelbashir14096545 invalidates an earlier APPROVED override!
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
                    "body": "Hold on, wait for fix.",
                },
            ]
        )
        rc, out = r.gate(
            "evolution_check.py",
            r.base_sha,
            head,
            env={"PR_BASE_REF": "main", "HEAD_SHA": head, "TENGOKU_PR_REVIEWS_JSON": revoked_reviews},
        )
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
        rc, out = r.gate(
            "evolution_check.py",
            r.base_sha,
            head,
            env={"PR_BASE_REF": "main", "HEAD_SHA": head, "TENGOKU_PR_REVIEWS_JSON": good_reviews},
        )
        self.assertEqual(rc, 0, out)
        self.assertIn("WAIVED by mikaelbashir14096545", out)

    def test_missing_frugal_parity_proof_blocks_graduation(self) -> None:
        r, _ = self._build_promote_repo(100, drop_count=0)
        self.addCleanup(r.cleanup)
        grad = json.loads((r.dir / "data/evolution/v4.37.1/graduation.json").read_text(encoding="utf-8"))
        grad["feature_parity_proof"]["tools_verified"] = sorted(ec.REQUIRED_PARITY_TOOLS - {"frugal"})
        r.write("data/evolution/v4.37.1/graduation.json", json.dumps(grad))
        head = r.commit("drop frugal from parity proof")
        rc, out = r.gate("evolution_check.py", r.base_sha, head, env={"PR_BASE_REF": "main"})
        self.assertEqual(rc, 1)
        self.assertIn("frugal", out)

    def test_promote_affirmative_allowlist_blocks_trusted_and_schema_smuggling(self) -> None:
        # Regression test for Hacktron CMO-FD-10 & Gitar: smuggling data/trusted/* or schemas/* in promote
        r, _ = self._build_promote_repo(10, drop_count=0)
        self.addCleanup(r.cleanup)
        r.write("data/trusted/forged.jsonl", '{"not_a_valid_record": true}\n')
        r.write("schemas/unrelated.json", '{"unrelated": true}\n')
        head = r.commit("smuggle trusted and schema")

        rc, out = r.gate("evolution_check.py", r.base_sha, head, env={"PR_BASE_REF": "main"})
        self.assertEqual(rc, 1)
        self.assertIn("data/trusted/forged.jsonl", out)
        self.assertIn("schemas/unrelated.json", out)

        rc_q, out_q = r.gate("queue_targets.py", r.base_sha, head)
        self.assertEqual(rc_q, 1)
        self.assertIn("disallowed paths", out_q)

    def test_promote_fail_closed_base_ref_tree_binding_ic_and_fake_upstream(self) -> None:
        r, head = self._build_promote_repo(10, drop_count=0)
        self.addCleanup(r.cleanup)

        # Unset PR_BASE_REF MUST fail closed
        rc, out = r.gate("evolution_check.py", r.base_sha, head, env={"PR_BASE_REF": ""})
        self.assertEqual(rc, 1)
        self.assertIn("must target 'main' exactly", out)

        # Wrong tengoku_tree_sha MUST fail
        grad = json.loads((r.dir / "data/evolution/v4.37.1/graduation.json").read_text(encoding="utf-8"))
        bad_tree = {**grad, "tengoku_tree_sha": "f" * 40}
        r.write("data/evolution/v4.37.1/graduation.json", json.dumps(bad_tree))
        h_tree = r.commit("bad tree sha")
        rc, out = r.gate("evolution_check.py", r.base_sha, h_tree, env={"PR_BASE_REF": "main"})
        self.assertEqual(rc, 1)
        self.assertIn("tengoku_tree_sha", out)

        # Non-zero sorry_axioms in independent_check MUST fail
        bad_ic = {**grad, "independent_check": {**IND_CHECK, "sorry_axioms": 1}}
        r.write("data/evolution/v4.37.1/graduation.json", json.dumps(bad_ic))
        h_ic = r.commit("sorry in independent check")
        rc, out = r.gate("evolution_check.py", r.base_sha, h_ic, env={"PR_BASE_REF": "main"})
        self.assertEqual(rc, 1)
        self.assertIn("sorry_axioms", out)

        # Forged upstream-updates.json with fabricated new_commit not in head manifest MUST fail
        r.write("data/evolution/v4.37.1/graduation.json", json.dumps(grad))
        r.write(
            "data/evolution/v4.37.1/upstream-updates.json",
            json.dumps(
                {
                    "schema": 1,
                    "libraries": {
                        "alpha-lib": {
                            "old_commit": "1" * 40,
                            "new_commit": "9" * 40,
                            "reason": "Fabricated upstream update commit not present in head manifest.",
                        }
                    },
                }
            ),
        )
        h_up = r.commit("forged upstream update")
        rc, out = r.gate("evolution_check.py", r.base_sha, h_up, env={"PR_BASE_REF": "main"})
        self.assertEqual(rc, 1)
        self.assertIn("does not match head tree", out)

    def test_credits_still_protects_modified_files_during_evolution_promote(self) -> None:
        r, _ = self._build_promote_repo(10, drop_count=0)
        self.addCleanup(r.cleanup)
        # Stripping Authors: from a modified intake .lean file MUST still be caught by credits.py
        r.write("Tengoku/AlphaLib/Mod.lean", "theorem ok : True := trivial\n")
        head = r.commit("strip author credit on promote")
        proc = subprocess.run(
            [sys.executable, str(CI / "credits.py"), r.base_sha, head, "--evolution-promote"],
            cwd=r.dir,
            capture_output=True,
            text=True,
            env={**os.environ, "TENGOKU_CI_ROOT": str(r.dir)},
        )
        self.assertEqual(proc.returncode, 1)
        self.assertIn("Tengoku/AlphaLib/Mod.lean", proc.stdout + proc.stderr)


if __name__ == "__main__":
    unittest.main()
