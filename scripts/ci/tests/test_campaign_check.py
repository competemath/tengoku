"""ci_paths.py and campaign_check.py: a CI-class change needs a campaign or the approver's waiver, and what is CI-class is decided by the files.

Real case (tengoku#1025/#1026, 2026-11-21): scripts/roots_tree.py is outside scripts/ci/, yet scripts/ci/roots_check.py imports it inside a function to recompute what a roots PR must be, and
classify.py imports roots_check: a change to it changes a gate. It went in without a campaign because it was judged "a library module". The fixture reproduces exactly those relations.
"""

import base64
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import campaign_check as cc
import ci_paths as cp

SHA = "a" * 40
OLD = "b" * 40
APPROVER = "mikaelbashir14096545"

TREE = {
    ".github/workflows/pr-gate.yml": 'jobs:\n  classify:\n    steps:\n      - run: python3 scripts/ci/classify.py "$BASE" "$HEAD"\n',
    ".github/workflows/leakscan-tests.yml": "jobs:\n  fixture:\n    steps:\n      - run: python3 scripts/ci/roots_gate.py < report.txt\n",
    "scripts/ci/classify.py": "from _git import changed_files\nfrom roots_check import is_roots\n",
    "scripts/ci/_git.py": "import os\n",
    "scripts/ci/roots_check.py": "import sys\n\n\ndef is_roots(base, head):\n    sys.path.insert(0, 'scripts')\n    import roots_tree  # a late import, inside the function\n    return roots_tree.roots_of(head)\n",
    "scripts/ci/roots_gate.py": "import re\n",
    "scripts/roots_tree.py": "import re\nfrom autonames import pascal\n",
    "scripts/autonames.py": "X = 1\n",
    "scripts/generate.py": "import roots_tree_unused_name\nprint('a generator no gate runs')\n",
    "scripts/ci/campaign/gate.sh": "scripts/ci/classify.py\n",
    "scripts/helper.sh": "echo scripts/generate.py\n",
}


class CiPaths(unittest.TestCase):
    def test_a_module_outside_scripts_ci_that_a_gate_imports_is_ci_class(self):
        ci = cp.ci_files(["scripts/roots_tree.py"], TREE)
        self.assertIn("scripts/roots_tree.py", ci)
        self.assertIn("scripts/ci/roots_check.py", ci["scripts/roots_tree.py"])  # and says who uses it

    def test_the_closure_goes_all_the_way(self):
        self.assertIn("scripts/autonames.py", cp.ci_files(["scripts/autonames.py"], TREE))  # roots_tree imports it

    def test_direct_paths(self):
        for p in (".github/workflows/anything.yml", "scripts/ci/new_gate.py", "scripts/ci/tests/test_x.py", ".github/CODEOWNERS"):
            self.assertIn(p, cp.ci_files([p], TREE), p)

    def test_not_ci_class(self):
        for p in (
            "scripts/generate.py",
            "scripts/helper.sh",
            "docs/x.md",
            "README.md",
            "Tengoku/Foo.lean",
            "data/tentative/a.jsonl",
            "scripts/ci/campaign/README.md",
        ):
            self.assertNotIn(p, cp.ci_files([p], TREE), p)

    def test_a_late_import_counts_and_an_unparseable_file_imports_nothing(self):
        self.assertEqual(cp.python_imports("def f():\n    import roots_tree\n"), {"roots_tree"})
        self.assertEqual(cp.python_imports("def f(:\n"), set())

    def test_an_unknown_module_is_not_a_file(self):
        self.assertEqual(cp.references("scripts/ci/x.py", "import json\nimport nothing_here\n", set(TREE)), set())


class RealTree(unittest.TestCase):
    """the repository's own scripts and workflows (the checkout CI runs in; TENGOKU_CI_ROOT points elsewhere): the case that was missed is true of the real files, not only of the fixture"""

    ROOT = Path(__import__("os").environ.get("TENGOKU_CI_ROOT") or Path(__file__).resolve().parents[3])

    def test_roots_tree_is_a_gate_dependency_in_the_real_tree(self):
        files = cc.tree_files(self.ROOT)
        if "scripts/roots_tree.py" not in files:
            self.skipTest("no checkout of the repository here")
        self.assertIn("scripts/roots_tree.py", cp.ci_files(["scripts/roots_tree.py"], files))
        self.assertNotIn("scripts/harvest.py", cp.ci_files(["scripts/harvest.py"], files))  # a tool no gate reaches stays out


def review(login, body, commit=SHA, at="2026-11-21T12:00:00Z", state="COMMENTED"):
    return {"user": {"login": login}, "body": body, "commit_id": commit, "submitted_at": at, "state": state}


GOOD = "campaign-waiver: only a comment of the roots_tree docstring changes, no behaviour"


class Waiver(unittest.TestCase):
    def verdict(self, changed, reviews):
        return cc.verdict(changed, TREE, reviews, APPROVER, SHA)

    def test_not_ci_class_passes_without_anything(self):
        ok, msg = self.verdict(["docs/x.md", "scripts/generate.py"], [])
        self.assertTrue(ok)
        self.assertIn("no campaign needed", msg)

    def test_ci_class_without_a_waiver_fails_and_says_what_to_do(self):
        ok, msg = self.verdict(["scripts/roots_tree.py"], [])
        self.assertFalse(ok)
        self.assertIn("scripts/roots_tree.py", msg)
        self.assertIn("campaign-waiver", msg)

    def test_the_approvers_waiver_on_the_head_passes(self):
        ok, msg = self.verdict(["scripts/roots_tree.py"], [review(APPROVER, GOOD)])
        self.assertTrue(ok)
        self.assertIn("waived by " + APPROVER, msg)

    def test_a_waiver_by_anyone_else_is_refused(self):
        for who in ("mikael-bashir", "gitar-bot", "somebody"):
            ok, msg = self.verdict(["scripts/roots_tree.py"], [review(who, GOOD)])
            self.assertFalse(ok, who)
            self.assertIn("not by " + APPROVER, msg)

    def test_a_waiver_on_an_older_commit_is_void(self):
        ok, msg = self.verdict(["scripts/roots_tree.py"], [review(APPROVER, GOOD, commit=OLD)])
        self.assertFalse(ok)
        self.assertIn("a push voids it", msg)

    def test_a_short_reason_is_refused(self):
        ok, msg = self.verdict(["scripts/roots_tree.py"], [review(APPROVER, "campaign-waiver: fine")])
        self.assertFalse(ok)
        self.assertIn("under 20 characters", msg)

    def test_trailing_spaces_do_not_make_a_short_reason_long(self):
        ok, msg = self.verdict(["scripts/roots_tree.py"], [review(APPROVER, "campaign-waiver: fine" + " " * 40)])
        self.assertFalse(ok)
        self.assertIn("under 20 characters", msg)

    def test_a_crafted_body_of_spaces_is_handled_at_once(self):
        import time

        t = time.time()
        cc.waiver([review(APPROVER, "campaign-waiver: x" + " \t" * 20000 + "y\n" * 3)], APPROVER, SHA)
        self.assertLess(time.time() - t, 1.0)

    def test_the_account_name_is_compared_without_case(self):
        ok, _ = self.verdict(["scripts/roots_tree.py"], [review(APPROVER.upper(), GOOD)])
        self.assertTrue(ok)

    def test_a_newer_good_waiver_beats_an_older_bad_one(self):
        reviews = [review(APPROVER, "campaign-waiver: short", at="2026-11-21T11:00:00Z"), review(APPROVER, GOOD, at="2026-11-21T12:00:00Z")]
        self.assertTrue(self.verdict(["scripts/ci/new_gate.py"], reviews)[0])

    def test_an_approval_without_the_line_is_not_a_waiver(self):
        ok, _ = self.verdict(["scripts/roots_tree.py"], [review(APPROVER, "approved, looks good")])
        self.assertFalse(ok)

    def test_only_an_approving_or_commenting_review_waives(self):
        for state, ok_expected in (
            ("APPROVED", True),
            ("COMMENTED", True),
            ("DISMISSED", False),
            ("CHANGES_REQUESTED", False),
            ("PENDING", False),
        ):
            ok, _ = self.verdict(["scripts/roots_tree.py"], [review(APPROVER, GOOD, state=state)])
            self.assertEqual(ok, ok_expected, state)

    def test_the_approver_is_a_constant_of_the_script_not_a_repository_variable(self):
        self.assertEqual(cc.APPROVER, "mikaelbashir14096545")
        self.assertEqual(cc.SANDBOX_REPO, "competemath/tengoku-sandbox")
        workflow = Path(cc.__file__).resolve().parents[2] / ".github" / "workflows" / "campaign-gate.yml"
        if workflow.exists():
            self.assertNotIn("APPROVER", workflow.read_text())


class AttestedCampaign(unittest.TestCase):
    EXPECTED_BYTES = b'{"required_capabilities":["pr_gates"]}\n'
    EXPECTED_HASH = hashlib.sha256(EXPECTED_BYTES).hexdigest()

    def _good_result(self, **overrides):
        base = {
            "schema": 1,
            "tengoku_repo": "competemath/tengoku",
            "tengoku_sha": SHA,
            "sandbox_sha": "c" * 40,
            "sandbox_run": "998877",
            "expected_sha256": self.EXPECTED_HASH,
            "run_job": "success",
            "ok": True,
            "verdict": {"ok": True, "enforced": ["pr_gates", "workflow_rules", "axiom_scan"], "skipped": [], "failures": []},
        }
        base.update(overrides)
        return base

    def test_verify_campaign_result_accepts_valid_and_rejects_every_forgery_or_mismatch(self):
        ok, msg = cc.verify_campaign_result(self._good_result(), "competemath/tengoku", SHA, self.EXPECTED_HASH, run_id=998877)
        self.assertTrue(ok, msg)
        self.assertIn("998877", msg)

        # Must reject non-dict, wrong schema, wrong repo, wrong sha, mismatched sandbox_run, stale expected_sha256, non-success run_job, string "true", and failed verdict
        for bad, r_id, needle in (
            ("not-a-dict", None, "not a JSON object"),
            (self._good_result(schema=2), None, "unsupported campaign result schema"),
            (self._good_result(tengoku_repo="competemath/other"), None, "not competemath/tengoku"),
            (self._good_result(tengoku_sha=OLD), None, f"not {SHA}"),
            (self._good_result(sandbox_run="111111"), 998877, "does not match downloaded run 998877"),
            (self._good_result(expected_sha256="0" * 64), None, "expectation that has changed"),
            (self._good_result(run_job="failure"), None, "sandbox run job ended"),
            (self._good_result(ok="true"), None, "campaign failed"),
            (
                self._good_result(ok=False, verdict={"ok": False, "failures": ["delete_in_staging passed"]}),
                None,
                "delete_in_staging passed",
            ),
        ):
            v_ok, v_msg = cc.verify_campaign_result(bad, "competemath/tengoku", SHA, self.EXPECTED_HASH, run_id=r_id)
            self.assertFalse(v_ok, bad)
            self.assertIn(needle, v_msg)

    def test_verdict_passes_on_attested_campaign_without_waiver_and_reports_campaign_failure(self):
        ok, msg = cc.verdict(
            ["scripts/roots_tree.py"],
            TREE,
            [],
            APPROVER,
            SHA,
            campaign=(True, "attested sandbox campaign (competemath/tengoku-sandbox run 998877)"),
        )
        self.assertTrue(ok)
        self.assertIn("verified by attested sandbox campaign", msg)

        ok_fail, msg_fail = cc.verdict(
            ["scripts/roots_tree.py"],
            TREE,
            [],
            APPROVER,
            SHA,
            campaign=(False, "Sigstore attestation verification failed on run 998877"),
        )
        self.assertFalse(ok_fail)
        self.assertIn("Sigstore attestation verification failed", msg_fail)

    def test_fetch_and_verify_sandbox_campaign_end_to_end_and_failure_paths(self):
        # 1. Invalid SHA / repo rejected immediately
        self.assertFalse(cc.fetch_and_verify_sandbox_campaign("competemath/tengoku", "not-a-sha", max_wait_s=0)[0])
        self.assertFalse(cc.fetch_and_verify_sandbox_campaign("bad repo!", SHA, max_wait_s=0)[0])

        # 2. Missing expected.json on sandbox main returns fast without hanging
        with mock.patch("subprocess.run", return_value=subprocess.CompletedProcess(["gh"], 1, stdout="", stderr="404")):
            ok_no_wf, msg_no_wf = cc.fetch_and_verify_sandbox_campaign("competemath/tengoku", SHA, max_wait_s=60)
        self.assertFalse(ok_no_wf)
        self.assertIn("has no scripts/ci/sandbox_campaign/expected.json", msg_no_wf)

        exp_api_stdout = json.dumps({"content": base64.b64encode(self.EXPECTED_BYTES).decode("ascii")})
        runs_in_prog = json.dumps(
            [
                {"databaseId": 777777, "displayTitle": f"campaign {SHA}", "status": "completed", "headBranch": "fork-branch"},
                {"databaseId": 998877, "displayTitle": f"campaign {SHA}", "status": "in_progress", "headBranch": "main"},
            ]
        )
        runs_done = json.dumps(
            [
                {"databaseId": 777777, "displayTitle": f"campaign {SHA}", "status": "completed", "headBranch": "fork-branch"},
                {"databaseId": 998877, "displayTitle": f"campaign {SHA}", "status": "completed", "headBranch": "main"},
            ]
        )
        good_json = json.dumps(self._good_result())

        # 3. Filters to `--branch main` (ignoring non-main run 777777), waits one poll tick from in_progress -> completed, verifies Sigstore attestation, and passes!
        poll_count = [0]

        def fake_gh(cmd, **kwargs):
            if cmd[:2] == ["gh", "api"] and "expected.json" in cmd[2]:
                return subprocess.CompletedProcess(cmd, 0, stdout=exp_api_stdout, stderr="")
            if cmd[:3] == ["gh", "run", "list"]:
                self.assertIn("--branch", cmd)
                self.assertIn("main", cmd)
                poll_count[0] += 1
                out = runs_in_prog if poll_count[0] == 1 else runs_done
                return subprocess.CompletedProcess(cmd, 0, stdout=out, stderr="")
            if cmd[:3] == ["gh", "run", "download"]:
                self.assertEqual(cmd[3], "998877")
                dest = Path(cmd[cmd.index("-D") + 1])
                (dest / "result.json").write_text(good_json, encoding="utf-8")
                return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")
            if cmd[:3] == ["gh", "attestation", "verify"]:
                self.assertIn("--signer-workflow", cmd)
                self.assertIn("competemath/tengoku-sandbox/.github/workflows/campaign.yml", cmd)
                self.assertIn("refs/heads/main", cmd)
                return subprocess.CompletedProcess(cmd, 0, stdout="Verification succeeded!", stderr="")
            raise AssertionError(f"unexpected command: {cmd}")

        with mock.patch("subprocess.run", side_effect=fake_gh):
            ok_pass, msg_pass = cc.fetch_and_verify_sandbox_campaign(
                "competemath/tengoku",
                SHA,
                max_wait_s=60,
                poll_interval_s=10,
                sleep_fn=lambda _: None,
            )
        self.assertTrue(ok_pass, msg_pass)
        self.assertIn("998877", msg_pass)

        # 4. Attestation verification failure (even with whitespace-only stderr/stdout!) fails closed cleanly without IndexError!
        def fake_gh_bad_att(cmd, **kwargs):
            if cmd[:3] == ["gh", "attestation", "verify"]:
                return subprocess.CompletedProcess(cmd, 1, stdout="   \n  ", stderr="\n\t\n")
            return fake_gh(cmd, **kwargs)

        with mock.patch("subprocess.run", side_effect=fake_gh_bad_att):
            ok_att, msg_att = cc.fetch_and_verify_sandbox_campaign("competemath/tengoku", SHA, max_wait_s=0)
        self.assertFalse(ok_att)
        self.assertIn("Sigstore attestation verification failed on run 998877: verification failed", msg_att)

        # 4b. Whitespace-only stderr/stdout on `gh run list` failure also falls back cleanly without IndexError
        def fake_gh_bad_list(cmd, **kwargs):
            if cmd[:2] == ["gh", "api"]:
                return subprocess.CompletedProcess(cmd, 0, stdout=exp_api_stdout, stderr="")
            return subprocess.CompletedProcess(cmd, 1, stdout="\n  \n", stderr="   \n")

        with mock.patch("subprocess.run", side_effect=fake_gh_bad_list):
            ok_lst, msg_lst = cc.fetch_and_verify_sandbox_campaign("competemath/tengoku", SHA, max_wait_s=0)
        self.assertFalse(ok_lst)
        self.assertIn("gh run list failed", msg_lst)

        # 5. Start-timeout when no run exists
        def fake_gh_empty_runs(cmd, **kwargs):
            if cmd[:2] == ["gh", "api"]:
                return subprocess.CompletedProcess(cmd, 0, stdout=exp_api_stdout, stderr="")
            return subprocess.CompletedProcess(cmd, 0, stdout="[]", stderr="")

        with mock.patch("subprocess.run", side_effect=fake_gh_empty_runs):
            ok_to, msg_to = cc.fetch_and_verify_sandbox_campaign(
                "competemath/tengoku",
                SHA,
                max_wait_s=30,
                start_limit_s=10,
                poll_interval_s=10,
                sleep_fn=lambda _: None,
            )
        self.assertFalse(ok_to)
        self.assertIn("no sandbox campaign started", msg_to)

    def test_main_uses_attested_campaign_for_unwaived_ci_pr_and_skips_sandbox_when_waived(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            for rel, content in TREE.items():
                p = root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(content, encoding="utf-8")

            env = {
                "PR": "1055",
                "REPO": "competemath/tengoku",
                "SHA": SHA,
                "TENGOKU_CI_ROOT": str(root),
                "TENGOKU_CAMPAIGN_WAIT_SECONDS": "0",
            }
            # Unwaived CI-class PR -> calls fetch_and_verify_sandbox_campaign and returns 0 when attested campaign passes
            with (
                mock.patch.dict(os.environ, env, clear=False),
                mock.patch.object(cc, "gh_list", side_effect=[[{"filename": "scripts/roots_tree.py"}], []]),
                mock.patch.object(cc, "fetch_and_verify_sandbox_campaign", return_value=(True, "attested sandbox campaign")) as m_camp,
            ):
                self.assertEqual(cc.main(), 0)
                m_camp.assert_called_once()

            # Waived CI-class PR -> passes immediately without querying sandbox
            with (
                mock.patch.dict(os.environ, env, clear=False),
                mock.patch.object(cc, "gh_list", side_effect=[[{"filename": "scripts/roots_tree.py"}], [review(APPROVER, GOOD)]]),
                mock.patch.object(cc, "fetch_and_verify_sandbox_campaign") as m_camp_skip,
            ):
                self.assertEqual(cc.main(), 0)
                m_camp_skip.assert_not_called()


class GateData(unittest.TestCase):
    def test_the_data_files_a_gate_reads_are_ci_class(self):
        changed = [
            "schemas/allowed-options.json",
            "schemas/command-keywords.json",
            "lean-toolchain",
            "lakefile.toml",
            "tools/CommandKeywords.lean",
        ]
        self.assertEqual(set(cp.ci_files(changed, TREE)), set(changed))

    def test_the_registry_and_other_tools_are_not(self):
        changed = ["schemas/sources.json", "tools/harvest.py", "data/staging/x.jsonl", "docs/pr-classes.md"]
        self.assertEqual(cp.ci_files(changed, TREE), {})


class TreeFiles(unittest.TestCase):
    def test_a_checkout_under_a_folder_named_tests_keeps_its_files(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d) / "tests" / "checkout"
            (root / "scripts" / "ci").mkdir(parents=True)
            (root / "scripts" / "ci" / "gate.py").write_text("import roots_tree\n")
            (root / "scripts" / "roots_tree.py").write_text("x = 1\n")
            (root / "scripts" / "ci" / "tests").mkdir()
            (root / "scripts" / "ci" / "tests" / "test_gate.py").write_text("")
            files = cc.tree_files(root)
            self.assertEqual(
                set(files), {"scripts/ci/gate.py", "scripts/roots_tree.py"}
            )  # the checkout's own tests folder is skipped, the one above it is not
            self.assertIn("scripts/roots_tree.py", cp.ci_files(["scripts/roots_tree.py"], files))


if __name__ == "__main__":
    unittest.main()
