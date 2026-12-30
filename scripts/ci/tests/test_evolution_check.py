"""Comprehensive tests for Tengoku's protected Evolution Space gate (`scripts/ci/evolution_check.py`),
queue target wiring (`queue_targets.py`), classification (`classify.py`), and credits (`credits.py`)."""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import stat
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

REPO = "competemath/tengoku"
PARITY_REPO = "competemath/emissary-archangel"
PARITY_RUN_ID = 123456
PARITY_HEAD_SHA = "b" * 40
PARITY_CREATED_AT = "2099-01-01T00:00:00Z"
IC_RUN_ID = 777888
UNIT_BASE_SHA = "0" * 40
UNIT_HEAD_SHA = "1" * 40
UNIT_TOOLS_SHA = "c" * 64


def _make_parity_fixture(
    tengoku_commit: str = UNIT_BASE_SHA,
    tools_sha: str = UNIT_TOOLS_SHA,
    *,
    head_sha: str = PARITY_HEAD_SHA,
    emissary_commit: str | None = None,
    doc_tengoku_commit: str | None = None,
    doc_tools_sha: str | None = None,
    run_id: int = PARITY_RUN_ID,
    doc_run_id: int | None = None,
    bump_id: str = "v4.37.1",
    tc: str = "leanprover/lean4:v4.37.1",
    created_at: str = PARITY_CREATED_AT,
    title: str | None = None,
) -> tuple[dict, dict, bytes]:
    rep_bytes = json.dumps(
        {
            "schema": 1,
            "bump_id": bump_id,
            "run_id": run_id if doc_run_id is None else doc_run_id,
            "emissary_commit": head_sha if emissary_commit is None else emissary_commit,
            "tengoku_commit": tengoku_commit if doc_tengoku_commit is None else doc_tengoku_commit,
            "tengoku_tools_sha256": tools_sha if doc_tools_sha is None else doc_tools_sha,
            "toolchain": tc,
            "all_passed": True,
            "tools_verified": sorted(ec.REQUIRED_PARITY_TOOLS),
        },
        sort_keys=True,
    ).encode("utf-8")
    proof = {
        "repo": PARITY_REPO,
        "run_id": run_id,
        "head_sha": head_sha,
        "tengoku_commit": tengoku_commit,
        "tengoku_tools_sha256": tools_sha,
        "sha256": hashlib.sha256(rep_bytes).hexdigest(),
        "toolchain": tc,
        "tools_verified": sorted(ec.REQUIRED_PARITY_TOOLS),
    }
    run_meta = {
        "id": run_id,
        "status": "completed",
        "conclusion": "success",
        "event": "workflow_dispatch",
        "head_branch": "main",
        "head_sha": head_sha,
        "created_at": created_at,
        "head_repository": {"full_name": PARITY_REPO},
        "path": ".github/workflows/evolution-preflight.yml",
        "display_title": f"evolution-preflight {bump_id} ({tc})" if title is None else title,
    }
    return proof, run_meta, rep_bytes


PARITY_PROOF, PARITY_RUN_META, PARITY_REPORT_BYTES = _make_parity_fixture()
PARITY_SHA256 = PARITY_PROOF["sha256"]


def _make_ic_report_and_meta(
    commit: str,
    tc: str = "leanprover/lean4:v4.37.1",
    *,
    run_id: int = IC_RUN_ID,
    repo: str = REPO,
    status: str = "completed",
    conclusion: str = "success",
    event: str = "workflow_dispatch",
    head_branch: str = "main",
    head_repo: str | None = None,
    wf_path: str = ".github/workflows/independent-check.yml",
    title: str | None = None,
    run_url: str | None = None,
    nanoda_errors: int = 0,
    declarations_checked: int = 42000,
    shards: list[dict] | None = None,
    passed: bool = True,
    failures: list[str] | None = None,
    resting: dict[str, list[str]] | None = None,
    trusted_records: dict | None = None,
    extra_ax: dict | None = None,
) -> tuple[dict, dict, bytes]:
    ax: dict = {
        "passed": passed,
        "failures": [] if failures is None else failures,
        "resting_on_other_axioms": {"sorryAx": []} if resting is None else resting,
        "trusted_records": {
            "total": 100,
            "in_export": 100,
            "resting_only_on_standard_axioms": 100,
            "intake_theorems": 100,
            "resting_on_more": [],
            "missing_from_compiled_libraries": [],
            "intake_not_under_manifest_name": [],
        }
        if trusted_records is None
        else trusted_records,
    }
    if extra_ax:
        ax.update(extra_ax)
    rep = {
        "commit": commit,
        "toolchain": tc,
        "run": f"https://github.com/{repo}/actions/runs/{run_id}" if run_url is None else run_url,
        "nanoda": {"errors": nanoda_errors, "declarations_checked": declarations_checked},
        "axiom_scan": ax,
        "shards": [{"shard": 0, "roots": ["Tengoku"]}] if shards is None else shards,
    }
    rep_bytes = json.dumps(rep, sort_keys=True).encode("utf-8")
    digest = hashlib.sha256(rep_bytes).hexdigest()
    ic_obj = {
        "mode": "independent-check",
        "verdict": "PASS",
        "sorry_axioms": 0,
        "non_standard_axioms": 0,
        "all_theorems": True,
        "run_id": run_id,
        "commit": commit,
        "report_sha256": digest,
    }
    run_meta = {
        "id": run_id,
        "status": status,
        "conclusion": conclusion,
        "event": event,
        "head_branch": head_branch,
        "head_repository": {"full_name": repo if head_repo is None else head_repo},
        "path": wf_path,
        "display_title": f"independent check of {commit}" if title is None else title,
    }
    return ic_obj, run_meta, rep_bytes


def _make_att_json(
    source_digest: str,
    *,
    signer_digest: str | None = None,
    run_id: int = PARITY_RUN_ID,
    repo: str = PARITY_REPO,
    trigger: str = "workflow_dispatch",
    runner: str = "github-hosted",
) -> str:
    return json.dumps(
        [
            {
                "verificationResult": {
                    "signature": {
                        "certificate": {
                            "sourceRepositoryDigest": source_digest,
                            "buildSignerDigest": source_digest if signer_digest is None else signer_digest,
                            "runnerEnvironment": runner,
                            "githubWorkflowTrigger": trigger,
                            "runInvocationURI": f"https://github.com/{repo}/actions/runs/{run_id}/attempts/1",
                        }
                    }
                }
            }
        ]
    )


def _make_fake_gh_runner(
    *,
    parity_meta: dict | None = None,
    parity_bytes: bytes | None = None,
    parity_live_sha: str = PARITY_HEAD_SHA,
    parity_attested: bool = True,
    parity_att_run_id: int = PARITY_RUN_ID,
    ic_meta: dict | None = None,
    ic_bytes: bytes | None = None,
    reviews: list[dict] | None = None,
    fail_runs: bool = False,
):
    def fake_run(cmd: list[str], **_kw: object) -> subprocess.CompletedProcess[str]:
        if cmd[:2] == ["gh", "api"]:
            if fail_runs:
                return subprocess.CompletedProcess(cmd, 1, stdout="", stderr="HTTP 404")
            ep = cmd[2]
            if ep == f"repos/{PARITY_REPO}/git/ref/heads/main":
                return subprocess.CompletedProcess(cmd, 0, stdout=json.dumps({"object": {"sha": parity_live_sha}}), stderr="")
            if f"repos/{PARITY_REPO}/actions/runs/" in ep:
                if parity_meta is None:
                    return subprocess.CompletedProcess(cmd, 1, stdout="", stderr="missing parity fixture")
                return subprocess.CompletedProcess(cmd, 0, stdout=json.dumps(parity_meta), stderr="")
            if "/actions/runs/" in ep:
                if ic_meta is None:
                    return subprocess.CompletedProcess(cmd, 1, stdout="", stderr="missing ic fixture")
                return subprocess.CompletedProcess(cmd, 0, stdout=json.dumps(ic_meta), stderr="")
            if "/reviews" in ep:
                if reviews is None:
                    return subprocess.CompletedProcess(cmd, 1, stdout="", stderr="missing reviews fixture")
                return subprocess.CompletedProcess(cmd, 0, stdout="\n".join(json.dumps(r) for r in reviews) + "\n", stderr="")
        if cmd[:3] == ["gh", "run", "download"]:
            if fail_runs:
                return subprocess.CompletedProcess(cmd, 1, stdout="", stderr="artifact not found")
            out_dir = Path(cmd[cmd.index("-D") + 1])
            art = cmd[cmd.index("-n") + 1]
            if art.startswith("feature-parity-"):
                if parity_bytes is None:
                    return subprocess.CompletedProcess(cmd, 1, stdout="", stderr="no parity artifact")
                (out_dir / f"{art}.json").write_bytes(parity_bytes)
                return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")
            if art == "independent-check":
                if ic_bytes is None:
                    return subprocess.CompletedProcess(cmd, 1, stdout="", stderr="no ic artifact")
                (out_dir / "independent-check.json").write_bytes(ic_bytes)
                return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")
        if cmd[:3] == ["gh", "attestation", "verify"]:
            att_file = Path(cmd[3]) if len(cmd) > 3 else None
            if (
                parity_attested
                and att_file is not None
                and att_file.is_file()
                and parity_bytes is not None
                and att_file.read_bytes() == parity_bytes
                and "--repo" in cmd
                and cmd[cmd.index("--repo") + 1] == PARITY_REPO
                and "--source-ref" in cmd
                and cmd[cmd.index("--source-ref") + 1] == "refs/heads/main"
                and "--source-digest" in cmd
                and cmd[cmd.index("--source-digest") + 1] == parity_live_sha
                and "--signer-digest" in cmd
                and cmd[cmd.index("--signer-digest") + 1] == parity_live_sha
                and "--deny-self-hosted-runners" in cmd
                and "--format" in cmd
                and cmd[cmd.index("--format") + 1] == "json"
                and "--signer-workflow" in cmd
                and cmd[cmd.index("--signer-workflow") + 1] == f"{PARITY_REPO}/.github/workflows/evolution-preflight.yml"
            ):
                return subprocess.CompletedProcess(cmd, 0, stdout=_make_att_json(parity_live_sha, run_id=parity_att_run_id), stderr="")
            return subprocess.CompletedProcess(cmd, 1, stdout="", stderr="no attestation")
        return subprocess.CompletedProcess(cmd, 1, stdout="", stderr=f"unexpected command: {cmd}")

    return fake_run


FAKE_GH_SCRIPT = """#!/usr/bin/env python3
import hashlib, json, os, sys
from pathlib import Path

cfg = json.loads(Path(os.environ["FAKE_GH_CFG"]).read_text(encoding="utf-8"))
args = sys.argv[1:]
if args[:1] == ["api"]:
    ep = args[1]
    if ep in cfg.get("api", {}):
        print(cfg["api"][ep])
        sys.exit(0)
    sys.stderr.write(f"HTTP 404 for {ep}\\n")
    sys.exit(1)
if args[:2] == ["run", "download"]:
    art = args[args.index("-n") + 1]
    out_dir = Path(args[args.index("-D") + 1])
    if art in cfg.get("artifacts", {}):
        entry = cfg["artifacts"][art]
        (out_dir / entry["filename"]).write_text(entry["content"], encoding="utf-8")
        sys.exit(0)
    sys.stderr.write(f"missing artifact {art}\\n")
    sys.exit(1)
if args[:2] == ["attestation", "verify"]:
    tar_path = Path(args[2])
    rest = args[3:]
    def _opt(flag):
        return rest[rest.index(flag) + 1] if flag in rest and rest.index(flag) + 1 < len(rest) else None
    valid_wfs = {
        "competemath/emissary-archangel/.github/workflows/bump-library.yml",
        "competemath/emissary-archangel/.github/workflows/bump-sharded.yml",
        "competemath/emissary-archangel/.github/workflows/evolution-preflight.yml",
    }
    want_digest = cfg.get("parity_source_digest")
    wf = _opt("--signer-workflow")
    if (
        _opt("--repo") != "competemath/emissary-archangel"
        or _opt("--source-ref") != "refs/heads/main"
        or wf not in valid_wfs
        or "--deny-self-hosted-runners" not in rest
        or _opt("--format") != "json"
    ):
        sys.stderr.write(f"missing or invalid provenance constraints: {rest}\\n")
        sys.exit(1)
    if wf == "competemath/emissary-archangel/.github/workflows/evolution-preflight.yml":
        if not want_digest or _opt("--source-digest") != want_digest or _opt("--signer-digest") != want_digest:
            sys.stderr.write(f"missing or mismatched --source-digest/--signer-digest: {rest}\\n")
            sys.exit(1)
    digest = hashlib.sha256(tar_path.read_bytes()).hexdigest()
    allowed = cfg.get("attested_tars", {})
    bundle_sha = allowed.get(digest) if isinstance(allowed, dict) else (want_digest if digest in set(allowed) else None)
    if bundle_sha:
        run_id = cfg.get("parity_run_id", 123456)
        payload = [
            {
                "verificationResult": {
                    "signature": {
                        "certificate": {
                            "sourceRepositoryDigest": bundle_sha,
                            "buildSignerDigest": bundle_sha,
                            "runnerEnvironment": "github-hosted",
                            "githubWorkflowTrigger": "workflow_dispatch",
                            "runInvocationURI": f"https://github.com/competemath/emissary-archangel/actions/runs/{run_id}/attempts/1",
                        }
                    }
                }
            }
        ]
        print(json.dumps(payload))
        sys.exit(0)
    sys.stderr.write(f"no matching SLSA attestation for tar sha256 {digest}\\n")
    sys.exit(1)
sys.stderr.write(f"unsupported gh args: {args}\\n")
sys.exit(1)
"""


class EvoRepo:
    def __init__(self, libs: dict[str, tuple[str, list[str]]]):
        self.dir = Path(tempfile.mkdtemp(prefix="tg-evo-test-"))
        self.origin_dir = Path(tempfile.mkdtemp(prefix="tg-evo-origin-"))
        self.gh_dir = Path(tempfile.mkdtemp(prefix="tg-fake-gh-"))
        gh_bin = self.gh_dir / "gh"
        gh_bin.write_text(FAKE_GH_SCRIPT, encoding="utf-8")
        gh_bin.chmod(gh_bin.stat().st_mode | stat.S_IXUSR)
        subprocess.run(["git", "init", "-q", "--bare", str(self.origin_dir)], check=True)
        shutil.copytree(TREE / "schemas", self.dir / "schemas")
        self.git("init", "-q", "-b", "main")
        self.git("remote", "add", "origin", str(self.origin_dir))
        self.git("config", "user.email", "t@t")
        self.git("config", "user.name", "t")
        self.write("lean-toolchain", "leanprover/lean4:v4.34.0-rc2\n")
        self.write("lakefile.toml", 'name = "tengoku"\n')
        self.write("lake-manifest.json", '{"version": "1.1.0", "packages": []}\n')
        self.write("data/trusted/demo.jsonl", '{"name": "Demo.seed", "library": "demo"}\n')
        self.write("Tengoku.lean", "import Tengoku.Seed.Basic\n")
        self.write("Tengoku/Seed/Basic.lean", "theorem seed_ok : True := trivial\n")
        self.write("Tengoku/Core/Helper.lean", "-- Authors: Core Team\ntheorem core_ok : True := trivial\n")
        self.write("TengokuAxioms.lean", "-- stub axioms tool\n")
        self.write("TengokuExtract.lean", "-- stub extract tool\n")
        self.write("TengokuIsnad.lean", "-- stub isnad tool\n")
        self.write("TengokuLeak.lean", "-- stub leak tool\n")
        self.write("tools/CommandKeywords.lean", "-- stub command keywords tool\n")
        self.write("tools/splitcheck/olean_export/patch_lean4export.py", "# stub splitcheck patcher\n")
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
                        "statement": f"theorem {t} : True",
                        "module": f"Tengoku.{ns}.Mod",
                        "via": "equal",
                        "library": lib,
                        "toolchain": "leanprover/lean4:v4.34.0-rc2",
                        "source_url": f"https://github.com/example/{lib}/blob/{commit}/Mod.lean#L1",
                    }
                )
                for t in thms
            ]
            self.write(f"data/intake/{lib}/manifest.jsonl", "\n".join(lines) + "\n")
            self.write(
                f"data/intake/{lib}/report.json",
                json.dumps({"library": lib, "gate2_unjudged": [], "bundle_sha256": "a" * 64}),
            )
            corpora[lib] = {"repo": f"https://github.com/example/{lib}", "commit": commit}
        self.write("Tengoku/All.lean", "\n".join(all_lines) + "\n")
        self.write("schemas/sources.json", json.dumps({"allowed": [], "corpora": corpora}))
        self.commit("base")
        self.base_sha = self.git("rev-parse", "HEAD").strip()

    def cleanup(self) -> None:
        shutil.rmtree(self.dir, ignore_errors=True)
        shutil.rmtree(self.origin_dir, ignore_errors=True)
        shutil.rmtree(self.gh_dir, ignore_errors=True)

    def push_evolution_branch(self, bump_id: str, commit: str) -> None:
        self.git("push", "-q", "-f", "origin", f"{commit}:refs/heads/evolution/{bump_id}")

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

    def tools_sha256(self, rev: str) -> str:
        split_listing = [
            p.strip()
            for p in self.git("ls-tree", "-r", "--name-only", rev, "tools/splitcheck").splitlines()
            if ec._is_parity_splitcheck_path(p.strip())
        ]
        h = hashlib.sha256()
        for rel in sorted({*ec.TENGOKU_PARITY_REQUIRED_FILES, *split_listing}):
            raw = subprocess.run(["git", "show", f"{rev}:{rel}"], cwd=self.dir, capture_output=True, check=True).stdout
            h.update(f"{rel}\0{len(raw)}\0".encode())
            h.update(raw)
        return h.hexdigest()

    def bundle_tar_sha256(self, rev: str, lib: str) -> str:
        ns = ec.pascal(lib)
        members: dict[str, bytes] = {}
        mods = [p.strip() for p in self.git("ls-tree", "-r", "--name-only", rev, f"Tengoku/{ns}").splitlines() if p.strip()]
        for p in [f"Tengoku/{ns}.lean", *mods, f"data/intake/{lib}/manifest.jsonl", f"data/intake/{lib}/report.json"]:
            raw = subprocess.run(["git", "show", f"{rev}:{p}"], cwd=self.dir, capture_output=True, check=True).stdout
            key = p.split("/", 3)[3] if p.startswith("data/intake/") else p
            members[key] = raw
        with tempfile.TemporaryDirectory() as td:
            return ec.write_tar(members, str(Path(td) / "b.tar"))

    def configure_gh(
        self,
        *,
        parity_meta: dict | None = PARITY_RUN_META,
        parity_bytes: bytes | None = PARITY_REPORT_BYTES,
        parity_live_sha: str = PARITY_HEAD_SHA,
        ic_meta: dict | None = None,
        ic_bytes: bytes | None = None,
        reviews: list[dict] | None = None,
        attested_tars: list[str] | dict[str, str] | None = None,
        compare_statuses: dict[str, str | dict] | None = None,
        pr_number: str = "1059",
    ) -> dict[str, str]:
        api: dict[str, str] = {f"repos/{PARITY_REPO}/git/ref/heads/main": json.dumps({"object": {"sha": parity_live_sha}})}
        for spec, st in (compare_statuses or {}).items():
            payload = st if isinstance(st, dict) else {"status": st, "files": [{"filename": "README.md"}]}
            api[f"repos/{PARITY_REPO}/compare/{spec}"] = json.dumps(payload)
        artifacts: dict[str, dict[str, str]] = {}
        if isinstance(attested_tars, dict):
            all_attested: list[str] | dict[str, str] = dict(attested_tars)
        else:
            all_attested = {d: parity_live_sha for d in (attested_tars or [])}
        if parity_meta is not None:
            api[f"repos/{PARITY_REPO}/actions/runs/{PARITY_RUN_ID}"] = json.dumps(parity_meta)
        if parity_bytes is not None:
            artifacts["feature-parity-v4.37.1"] = {
                "filename": "feature-parity-v4.37.1.json",
                "content": parity_bytes.decode("utf-8"),
            }
            all_attested[hashlib.sha256(parity_bytes).hexdigest()] = parity_live_sha
        if ic_meta is not None:
            api[f"repos/{REPO}/actions/runs/{IC_RUN_ID}"] = json.dumps(ic_meta)
        if ic_bytes is not None:
            artifacts["independent-check"] = {
                "filename": "independent-check.json",
                "content": ic_bytes.decode("utf-8"),
            }
        if reviews is not None:
            api[f"repos/{REPO}/pulls/{pr_number}/reviews"] = "\n".join(json.dumps(r) for r in reviews)
        cfg_path = self.gh_dir / "cfg.json"
        cfg_path.write_text(
            json.dumps(
                {
                    "api": api,
                    "artifacts": artifacts,
                    "attested_tars": all_attested,
                    "parity_source_digest": parity_live_sha,
                }
            ),
            encoding="utf-8",
        )
        return {
            "PATH": f"{self.gh_dir}{os.pathsep}{os.environ.get('PATH', '')}",
            "FAKE_GH_CFG": str(cfg_path),
            "GITHUB_REPOSITORY": REPO,
        }

    def gate(
        self,
        script: str,
        base: str,
        head: str,
        *extra_args: str,
        env: dict[str, str] | None = None,
    ) -> tuple[int, str]:
        full_env = {**os.environ, "TENGOKU_CI_ROOT": str(self.dir)}
        for k in ("GITHUB_ACTIONS", "GITHUB_REPOSITORY", "PR_NUMBER", "PR_BASE_REF", "HEAD_SHA"):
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
        self.assertEqual(
            ec.detect_evolution_class([("A", "data/evolution/v4.37.1/seed.json"), ("A", "data/evolution/v4.37.1/graduation.json")]),
            ("evolution-promote", "v4.37.1"),
        )
        self.assertEqual(
            ec.detect_evolution_class([("A", "data/evolution/v4.37.1/seed.json"), ("A", "data/evolution/v4.38.0/graduation.json")]),
            (None, None),
        )
        self.assertEqual(ec.detect_evolution_class([("D", "data/evolution/v4.37.1/seed.json")]), (None, None))
        self.assertEqual(ec.detect_evolution_class([("A", "data/evolution/v4.10.0/seed.json")]), (None, None))

        self.assertTrue(ec.check_allowed_paths("evolution-seed", "v4.37.1", [], None))  # type: ignore[arg-type]
        self.assertTrue(ec.check_allowed_paths("evolution-promote", "v4.37.1", [], {}, None))
        self.assertTrue(ec.check_allowed_paths("bogus", "v4.37.1", [], {}))

        base_m = {
            "alpha-lib": ec.LibraryManifest(
                {"A.t1": "theorem A.t1 : True"}, {"A.t1": "equal"}, {"A.t1": "Tengoku.AlphaLib.Mod"}, set(), set()
            )
        }
        self.assertTrue(ec.is_allowed_promote_path("Tengoku/AlphaLib/Mod.lean", "v4.37.1", {"alpha-lib"}, {"AlphaLib"}))
        self.assertTrue(ec.is_allowed_promote_path("Tengoku/Seed/Basic.lean", "v4.37.1", {"alpha-lib"}, {"AlphaLib"}))
        self.assertTrue(ec.is_allowed_promote_path("data/evolution/v4.37.1/graduation.json", "v4.37.1", {"alpha-lib"}, {"AlphaLib"}))
        self.assertTrue(ec.is_allowed_promote_path("data/intake/alpha-lib/manifest.jsonl", "v4.37.1", {"alpha-lib"}, {"AlphaLib"}))
        self.assertTrue(ec.is_allowed_promote_path("data/intake/alpha-lib/parts/002.json", "v4.37.1", {"alpha-lib"}, {"AlphaLib"}))
        self.assertFalse(ec.is_allowed_promote_path("data/intake/attacker-lib/manifest.jsonl", "v4.37.1", {"alpha-lib"}, {"AlphaLib"}))
        self.assertFalse(ec.is_allowed_promote_path("data/intake/alpha-lib/evil.sh", "v4.37.1", {"alpha-lib"}, {"AlphaLib"}))
        self.assertFalse(ec.is_allowed_promote_path("Tengoku/Core/Helper.lean", "v4.37.1", {"alpha-lib"}, {"AlphaLib"}))
        self.assertFalse(ec.is_allowed_promote_path("Tengoku/Native/Foo.lean", "v4.37.1", {"native"}, {"Native"}))
        self.assertFalse(ec.is_allowed_promote_path("Tengoku/Studied/Foo.lean", "v4.37.1", {"studied"}, {"Studied"}))
        self.assertFalse(ec.is_allowed_promote_path("data/trusted/forged.jsonl", "v4.37.1", {"alpha-lib"}, {"AlphaLib"}))
        self.assertFalse(ec.is_allowed_promote_path("schemas/sources.json", "v4.37.1", {"alpha-lib"}, {"AlphaLib"}))
        # Dropping stale widget/** files is allowed on both evolution-seed and evolution-promote, but adding/modifying widget/** is forbidden.
        self.assertEqual(ec.check_allowed_paths("evolution-seed", "v4.38.0-rc2", [("D", "widget/src/penrose/README.md")], base_m), [])
        self.assertTrue(ec.check_allowed_paths("evolution-seed", "v4.38.0-rc2", [("A", "widget/src/evil.js")], base_m))
        self.assertEqual(
            ec.check_allowed_paths("evolution-promote", "v4.38.0-rc2", [("D", "widget/src/penrose/README.md")], base_m, base_m), []
        )
        self.assertTrue(ec.check_allowed_paths("evolution-promote", "v4.38.0-rc2", [("M", "widget/src/evil.js")], base_m, base_m))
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
            "head_sha": "short",
            "tengoku_commit": "short",
            "tengoku_tools_sha256": "short",
            "sha256": "short",
            "toolchain": "leanprover/lean4:v4.34.0-rc2",
            "tools_verified": "nope",
        }
        self.assertEqual(len(ec._validate_parity_proof(bad, "leanprover/lean4:v4.37.1", "p")), 8)

        base = UNIT_BASE_SHA
        head = UNIT_HEAD_SHA
        ic_commit = "2" * 40

        def expect_git_show(*a: str, **_k: object) -> str:
            if a == ("show", "-s", "--format=%cI", base):
                return "2026-12-26T00:00:00+00:00"
            if a == ("show", "-s", "--format=%cI", ic_commit):
                return "2026-12-26T01:00:00+00:00"
            self.fail(f"unexpected git args: {a}")

        # Without GITHUB_REPOSITORY -> fail closed (zero env-var backdoors!)
        with mock.patch.dict(os.environ, {}, clear=True):
            self.assertTrue(ec._fetch_verified_parity_proof(PARITY_PROOF, base, head, base, "v4.37.1", "leanprover/lean4:v4.37.1", "p"))

        # Valid live mocked run passes (verifies exact git show args, tools digest, --source-digest, --signer-digest, --deny-self-hosted-runners)
        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}, clear=True),
            mock.patch.object(
                ec.subprocess,
                "run",
                side_effect=_make_fake_gh_runner(parity_meta=PARITY_RUN_META, parity_bytes=PARITY_REPORT_BYTES),
            ),
            mock.patch.object(ec, "run", side_effect=expect_git_show),
            mock.patch.object(ec, "_compute_tengoku_tools_sha256", return_value=UNIT_TOOLS_SHA),
        ):
            self.assertEqual(
                ec._fetch_verified_parity_proof(PARITY_PROOF, base, head, base, "v4.37.1", "leanprover/lean4:v4.37.1", "p"), []
            )

        # Boundary: created_at == base commit timestamp passes; 1 second earlier fails!
        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}, clear=True),
            mock.patch.object(
                ec.subprocess,
                "run",
                side_effect=_make_fake_gh_runner(
                    parity_meta={**PARITY_RUN_META, "created_at": "2026-12-26T00:00:00Z"}, parity_bytes=PARITY_REPORT_BYTES
                ),
            ),
            mock.patch.object(ec, "run", side_effect=expect_git_show),
            mock.patch.object(ec, "_compute_tengoku_tools_sha256", return_value=UNIT_TOOLS_SHA),
        ):
            self.assertEqual(
                ec._fetch_verified_parity_proof(PARITY_PROOF, base, head, base, "v4.37.1", "leanprover/lean4:v4.37.1", "p"), []
            )

        # Timeout on gh api fails closed cleanly!
        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}, clear=True),
            mock.patch.object(ec.subprocess, "run", side_effect=subprocess.TimeoutExpired(["gh"], 60)),
        ):
            errs_to = ec._fetch_verified_parity_proof(PARITY_PROOF, base, head, base, "v4.37.1", "leanprover/lean4:v4.37.1", "p")
            self.assertEqual(len(errs_to), 1)
            self.assertIn("timed out", errs_to[0])

        # Hacktron CMO-FD-14 isolated defenses:
        # 1) Stale head_sha != live emissary-archangel main SHA -> MUST FAIL!
        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}, clear=True),
            mock.patch.object(
                ec.subprocess,
                "run",
                side_effect=_make_fake_gh_runner(parity_meta=PARITY_RUN_META, parity_bytes=PARITY_REPORT_BYTES, parity_live_sha="9" * 40),
            ),
            mock.patch.object(ec, "run", side_effect=expect_git_show),
            mock.patch.object(ec, "_compute_tengoku_tools_sha256", return_value=UNIT_TOOLS_SHA),
        ):
            errs_sha = ec._fetch_verified_parity_proof(PARITY_PROOF, base, head, base, "v4.37.1", "leanprover/lean4:v4.37.1", "p")
            self.assertEqual(len(errs_sha), 1)
            self.assertIn("head_sha", errs_sha[0])

        # 2) Run created_at 1 second before base commit timestamp ONLY -> MUST FAIL!
        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}, clear=True),
            mock.patch.object(
                ec.subprocess,
                "run",
                side_effect=_make_fake_gh_runner(
                    parity_meta={**PARITY_RUN_META, "created_at": "2026-12-25T23:59:59Z"}, parity_bytes=PARITY_REPORT_BYTES
                ),
            ),
            mock.patch.object(ec, "run", side_effect=expect_git_show),
            mock.patch.object(ec, "_compute_tengoku_tools_sha256", return_value=UNIT_TOOLS_SHA),
        ):
            errs_old = ec._fetch_verified_parity_proof(PARITY_PROOF, base, head, base, "v4.37.1", "leanprover/lean4:v4.37.1", "p")
            self.assertEqual(len(errs_old), 1)
            self.assertIn("predates base commit", errs_old[0])

        # 3) Run created_at after base BUT 1 second before reviewed ic_commit ONLY -> MUST FAIL!
        p_ic, m_ic, b_ic = _make_parity_fixture(tengoku_commit=ic_commit, created_at="2026-12-26T00:59:59Z")
        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}, clear=True),
            mock.patch.object(ec.subprocess, "run", side_effect=_make_fake_gh_runner(parity_meta=m_ic, parity_bytes=b_ic)),
            mock.patch.object(ec, "run", side_effect=expect_git_show),
            mock.patch.object(ec, "_compute_tengoku_tools_sha256", return_value=UNIT_TOOLS_SHA),
        ):
            errs_ic_old = ec._fetch_verified_parity_proof(p_ic, base, head, ic_commit, "v4.37.1", "leanprover/lean4:v4.37.1", "p")
            self.assertEqual(len(errs_ic_old), 1)
            self.assertIn("predates reviewed evolution commit", errs_ic_old[0])

        # 4) Artifact tengoku_commit bound to DIFFERENT/older commit ONLY -> MUST FAIL!
        p_wtg, m_wtg, b_wtg = _make_parity_fixture(tengoku_commit=base)
        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}, clear=True),
            mock.patch.object(ec.subprocess, "run", side_effect=_make_fake_gh_runner(parity_meta=m_wtg, parity_bytes=b_wtg)),
            mock.patch.object(ec, "run", side_effect=expect_git_show),
            mock.patch.object(ec, "_compute_tengoku_tools_sha256", return_value=UNIT_TOOLS_SHA),
        ):
            errs_wtg = ec._fetch_verified_parity_proof(p_wtg, base, head, ic_commit, "v4.37.1", "leanprover/lean4:v4.37.1", "p")
            self.assertEqual(len(errs_wtg), 2)
            self.assertTrue(all("tengoku_commit" in e for e in errs_wtg))

        # 5) Tengoku tools digest mismatch (tool file edited after parity run) ONLY -> MUST FAIL!
        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}, clear=True),
            mock.patch.object(
                ec.subprocess,
                "run",
                side_effect=_make_fake_gh_runner(parity_meta=PARITY_RUN_META, parity_bytes=PARITY_REPORT_BYTES),
            ),
            mock.patch.object(ec, "run", side_effect=expect_git_show),
            mock.patch.object(ec, "_compute_tengoku_tools_sha256", return_value="d" * 64),
        ):
            errs_tools = ec._fetch_verified_parity_proof(PARITY_PROOF, base, head, base, "v4.37.1", "leanprover/lean4:v4.37.1", "p")
            self.assertEqual(len(errs_tools), 2)
            self.assertTrue(all("tengoku_tools_sha256" in e for e in errs_tools))

        # 5b) Tengoku tool sources differ between expected_tengoku_commit and head -> MUST FAIL!
        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}, clear=True),
            mock.patch.object(
                ec.subprocess,
                "run",
                side_effect=_make_fake_gh_runner(parity_meta=PARITY_RUN_META, parity_bytes=PARITY_REPORT_BYTES),
            ),
            mock.patch.object(ec, "run", side_effect=expect_git_show),
            mock.patch.object(
                ec,
                "_compute_tengoku_tools_sha256",
                side_effect=lambda rev: UNIT_TOOLS_SHA if rev == head else "e" * 64,
            ),
        ):
            errs_diff_tools = ec._fetch_verified_parity_proof(PARITY_PROOF, base, head, base, "v4.37.1", "leanprover/lean4:v4.37.1", "p")
            self.assertEqual(len(errs_diff_tools), 1)
            self.assertIn("differ from head", errs_diff_tools[0])

        # 5c) _compute_tengoku_tools_sha256 edge cases: missing splitcheck or missing blob -> None (fail closed)
        self.assertFalse(ec._is_parity_splitcheck_path("other/file.py"))
        self.assertFalse(ec._is_parity_splitcheck_path("tools/splitcheck/__pycache__/x.pyc"))
        self.assertTrue(ec._is_parity_splitcheck_path("tools/splitcheck/pipeline.py"))
        with mock.patch.object(ec, "run", return_value="tools/splitcheck/pipeline.py\n"):
            self.assertIsNone(ec._compute_tengoku_tools_sha256(head))
        with (
            mock.patch.object(ec, "run", return_value=f"{ec.TENGOKU_PARITY_SPLITCHECK_REQUIRED}\n"),
            mock.patch.object(ec, "blob", return_value=None),
        ):
            self.assertIsNone(ec._compute_tengoku_tools_sha256(head))
        with (
            mock.patch.object(ec, "run", return_value=f"{ec.TENGOKU_PARITY_SPLITCHECK_REQUIRED}\n"),
            mock.patch.object(ec, "blob", return_value=b"ok"),
        ):
            self.assertEqual(len(ec._compute_tengoku_tools_sha256(head) or ""), 64)

        # 5d) Unresolvable base commit timestamp -> fail closed
        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}, clear=True),
            mock.patch.object(
                ec.subprocess,
                "run",
                side_effect=_make_fake_gh_runner(parity_meta=PARITY_RUN_META, parity_bytes=PARITY_REPORT_BYTES),
            ),
            mock.patch.object(ec, "run", return_value=""),
            mock.patch.object(ec, "_compute_tengoku_tools_sha256", return_value=UNIT_TOOLS_SHA),
        ):
            errs_ts = ec._fetch_verified_parity_proof(PARITY_PROOF, base, head, base, "v4.37.1", "leanprover/lean4:v4.37.1", "p")
            self.assertEqual(len(errs_ts), 1)
            self.assertIn("could not resolve commit timestamp", errs_ts[0])

        # 6) Artifact emissary_commit mismatch ONLY -> MUST FAIL!
        p_em, m_em, b_em = _make_parity_fixture(emissary_commit="8" * 40)
        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}, clear=True),
            mock.patch.object(ec.subprocess, "run", side_effect=_make_fake_gh_runner(parity_meta=m_em, parity_bytes=b_em)),
            mock.patch.object(ec, "run", side_effect=expect_git_show),
            mock.patch.object(ec, "_compute_tengoku_tools_sha256", return_value=UNIT_TOOLS_SHA),
        ):
            errs_em = ec._fetch_verified_parity_proof(p_em, base, head, base, "v4.37.1", "leanprover/lean4:v4.37.1", "p")
            self.assertEqual(len(errs_em), 1)
            self.assertIn("emissary_commit", errs_em[0])

        # 7) Missing SLSA attestation on parity artifact ONLY -> MUST FAIL!
        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}, clear=True),
            mock.patch.object(
                ec.subprocess,
                "run",
                side_effect=_make_fake_gh_runner(parity_meta=PARITY_RUN_META, parity_bytes=PARITY_REPORT_BYTES, parity_attested=False),
            ),
            mock.patch.object(ec, "run", side_effect=expect_git_show),
            mock.patch.object(ec, "_compute_tengoku_tools_sha256", return_value=UNIT_TOOLS_SHA),
        ):
            errs_att = ec._fetch_verified_parity_proof(PARITY_PROOF, base, head, base, "v4.37.1", "leanprover/lean4:v4.37.1", "p")
            self.assertEqual(len(errs_att), 1)
            self.assertIn("SLSA provenance verification", errs_att[0])

        # 7b) Sigstore OIDC certificate runInvocationURI bound to DIFFERENT run_id -> MUST FAIL!
        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}, clear=True),
            mock.patch.object(
                ec.subprocess,
                "run",
                side_effect=_make_fake_gh_runner(parity_meta=PARITY_RUN_META, parity_bytes=PARITY_REPORT_BYTES, parity_att_run_id=999999),
            ),
            mock.patch.object(ec, "run", side_effect=expect_git_show),
            mock.patch.object(ec, "_compute_tengoku_tools_sha256", return_value=UNIT_TOOLS_SHA),
        ):
            errs_uri = ec._fetch_verified_parity_proof(PARITY_PROOF, base, head, base, "v4.37.1", "leanprover/lean4:v4.37.1", "p")
            self.assertEqual(len(errs_uri), 1)
            self.assertIn("SLSA provenance verification", errs_uri[0])

        # 8) Artifact run_id mismatch ONLY -> MUST FAIL!
        wrong_rid_proof, _, wrong_rid_bytes = _make_parity_fixture(doc_run_id=999999)
        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}, clear=True),
            mock.patch.object(
                ec.subprocess,
                "run",
                side_effect=_make_fake_gh_runner(parity_meta=PARITY_RUN_META, parity_bytes=wrong_rid_bytes),
            ),
            mock.patch.object(ec, "run", side_effect=expect_git_show),
            mock.patch.object(ec, "_compute_tengoku_tools_sha256", return_value=UNIT_TOOLS_SHA),
        ):
            errs_rid = ec._fetch_verified_parity_proof(wrong_rid_proof, base, head, base, "v4.37.1", "leanprover/lean4:v4.37.1", "p")
            self.assertEqual(len(errs_rid), 1)
            self.assertIn("artifact run_id", errs_rid[0])

        # 9) Substring-only display_title spoof ONLY -> MUST FAIL!
        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}, clear=True),
            mock.patch.object(
                ec.subprocess,
                "run",
                side_effect=_make_fake_gh_runner(
                    parity_meta={**PARITY_RUN_META, "display_title": "fake evolution-preflight v4.37.1 (leanprover/lean4:v4.37.1)"},
                    parity_bytes=PARITY_REPORT_BYTES,
                ),
            ),
            mock.patch.object(ec, "run", side_effect=expect_git_show),
            mock.patch.object(ec, "_compute_tengoku_tools_sha256", return_value=UNIT_TOOLS_SHA),
        ):
            errs_title = ec._fetch_verified_parity_proof(PARITY_PROOF, base, head, base, "v4.37.1", "leanprover/lean4:v4.37.1", "p")
            self.assertEqual(len(errs_title), 1)
            self.assertIn("title", errs_title[0])

        # Forged self-declared sha256 + wrong bump_id + unhashable tools_verified + wrong run metadata
        forged_rep = json.dumps(
            {
                "bump_id": "v4.36.0",
                "toolchain": "leanprover/lean4:v4.34.0-rc2",
                "all_passed": False,
                "sha256": PARITY_SHA256,
                "tools_verified": [{"unhashable": 1}],
            }
        ).encode("utf-8")
        bad_meta = {
            "id": 999,
            "status": "in_progress",
            "conclusion": "failure",
            "event": "pull_request",
            "head_branch": "evil",
            "head_sha": "deadbeef",
            "created_at": "bad-ts",
            "head_repository": {"full_name": "evil/fork"},
            "path": ".github/workflows/other.yml",
            "display_title": "wrong",
        }
        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}, clear=True),
            mock.patch.object(
                ec.subprocess,
                "run",
                side_effect=_make_fake_gh_runner(parity_meta=bad_meta, parity_bytes=forged_rep),
            ),
            mock.patch.object(ec, "run", return_value="2026-12-26T00:00:00+00:00"),
            mock.patch.object(ec, "_compute_tengoku_tools_sha256", return_value=None),
        ):
            f_errs = ec._fetch_verified_parity_proof(PARITY_PROOF, base, head, "bad-sha", "v4.37.1", "leanprover/lean4:v4.37.1", "p")
            self.assertGreaterEqual(len(f_errs), 18)
            self.assertTrue(any("sha256 mismatch" in e for e in f_errs))
            self.assertTrue(any("malformed tools_verified" in e for e in f_errs))

        # Malformed run JSON / missing artifact / unreadable artifact JSON
        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}, clear=True),
            mock.patch.object(
                ec.subprocess,
                "run",
                return_value=subprocess.CompletedProcess(["gh"], 0, stdout="{bad", stderr=""),
            ),
        ):
            self.assertTrue(ec._fetch_verified_parity_proof(PARITY_PROOF, base, head, base, "v4.37.1", "leanprover/lean4:v4.37.1", "p"))

        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}, clear=True),
            mock.patch.object(
                ec.subprocess,
                "run",
                side_effect=_make_fake_gh_runner(parity_meta=PARITY_RUN_META, parity_bytes=b"not-json"),
            ),
            mock.patch.object(ec, "run", return_value="2026-12-26T00:00:00+00:00"),
        ):
            self.assertTrue(ec._fetch_verified_parity_proof(PARITY_PROOF, base, head, base, "v4.37.1", "leanprover/lean4:v4.37.1", "p"))

    def test_verify_independent_check_live_fail_closed_and_tampering(self) -> None:
        tg = "1" * 40
        ins = "2" * 40
        tr_tree = "3" * 40
        commit = "e" * 40
        head = "f" * 40
        self.assertTrue(ec._verify_independent_check("bad", head, "leanprover/lean4:v4.37.1", tg, ins, "ic"))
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
        self.assertEqual(len(ec._verify_independent_check(bad_ic, head, "leanprover/lean4:v4.37.1", tg, ins, "ic")), 8)

        good_ic, good_meta, good_bytes = _make_ic_report_and_meta(commit)

        # Hacktron CMO-FD-11: self-attested JSON with NO CI context MUST FAIL CLOSED!
        with mock.patch.dict(os.environ, {}, clear=True):
            errs = ec._verify_independent_check(good_ic, head, "leanprover/lean4:v4.37.1", tg, ins, "ic")
            self.assertTrue(errs and "fail-closed" in errs[0])

        def fake_git(*a: str, **_k: object) -> str:
            arg = a[-1]
            if arg.endswith("^{commit}"):
                return commit
            if arg.endswith(":Tengoku"):
                return tg
            if arg.endswith(":data/intake"):
                return ins
            if arg.endswith(":data/trusted"):
                return tr_tree
            return ""

        # Valid verified report + matching git trees & build files passes
        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}, clear=True),
            mock.patch.object(
                ec.subprocess,
                "run",
                side_effect=_make_fake_gh_runner(ic_meta=good_meta, ic_bytes=good_bytes),
            ),
            mock.patch.object(ec, "run", side_effect=fake_git),
            mock.patch.object(ec, "blob", return_value=b"leanprover/lean4:v4.37.1\n"),
        ):
            self.assertEqual(ec._verify_independent_check(good_ic, head, "leanprover/lean4:v4.37.1", tg, ins, "ic"), [])

        # Tampered run metadata, report fields, nanoda errors, empty shards, sorryAx, trusted_records, and mismatched files
        _, bad_meta, bad_bytes = _make_ic_report_and_meta(
            "d" * 40,
            tc="leanprover/lean4:v4.34.0-rc2",
            status="queued",
            conclusion="failure",
            event="pull_request",
            head_branch="evil",
            head_repo="evil/fork",
            wf_path=".github/workflows/fake.yml",
            title="wrong title",
            run_url="https://github.com/evil/tengoku/actions/runs/1",
            nanoda_errors=1,
            declarations_checked=0,
            shards=[],
            passed=True,
            failures=["bad"],
            resting={"sorryAx": ["Foo.bar"]},
            trusted_records={
                "resting_on_more": ["x"],
                "missing_from_compiled_libraries": ["y"],
                "intake_not_under_manifest_name": ["z"],
            },
            extra_ax={"sorry": 2},
        )
        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}, clear=True),
            mock.patch.object(
                ec.subprocess,
                "run",
                side_effect=_make_fake_gh_runner(ic_meta=bad_meta, ic_bytes=bad_bytes),
            ),
            mock.patch.object(ec, "run", side_effect=lambda *a, **_k: commit if "^{commit}" in a[-1] else "9" * 40),
            mock.patch.object(ec, "blob", side_effect=lambda ref, rel: b"a" if ref == head else b"b"),
        ):
            errs = ec._verify_independent_check(good_ic, head, "leanprover/lean4:v4.37.1", tg, ins, "ic")
            self.assertGreaterEqual(len(errs), 20)
            self.assertTrue(any("nanoda.errors" in e for e in errs))
            self.assertTrue(any("sorryAx" in e for e in errs))
            self.assertTrue(any("lakefile.toml differs" in e for e in errs))

        # Unresolvable checked commit fails closed
        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}, clear=True),
            mock.patch.object(
                ec.subprocess,
                "run",
                side_effect=_make_fake_gh_runner(ic_meta=good_meta, ic_bytes=good_bytes),
            ),
            mock.patch.object(ec, "run", return_value=""),
        ):
            errs = ec._verify_independent_check(good_ic, head, "leanprover/lean4:v4.37.1", tg, ins, "ic")
            self.assertTrue(any("not resolvable" in e for e in errs))

        # API failures fail closed
        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO}, clear=True),
            mock.patch.object(ec.subprocess, "run", side_effect=_make_fake_gh_runner(fail_runs=True)),
        ):
            self.assertTrue(
                ec._fetch_verified_parity_proof(
                    PARITY_PROOF, UNIT_BASE_SHA, head, UNIT_BASE_SHA, "v4.37.1", "leanprover/lean4:v4.37.1", "p"
                )
            )
            self.assertTrue(ec._verify_independent_check(good_ic, head, "leanprover/lean4:v4.37.1", tg, ins, "ic"))

        # PR reviews fetch
        with (
            mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": REPO, "PR_NUMBER": "1059"}, clear=True),
            mock.patch.object(ec.subprocess, "run", side_effect=_make_fake_gh_runner(reviews=[{"state": "APPROVED"}])),
        ):
            self.assertEqual(ec._fetch_pr_reviews(), [{"state": "APPROVED"}])

        self.assertFalse(ec.is_evolution_seed("a", "--staged"))
        self.assertFalse(ec.is_evolution_promote("a", "--staged"))
        with self.assertRaises(SystemExit):
            ec.main([])

    def test_verify_override_review_edge_cases_fail_closed(self) -> None:
        head = "a" * 40
        ok, msg = ec.verify_override_review(
            [{"state": "CHANGES_REQUESTED", "commit_id": head, "user": {"login": ec.OVERRIDE_APPROVER}, "body": "wait"}],
            ec.OVERRIDE_APPROVER,
            head,
            "v4.37.1",
        )
        self.assertFalse(ok)
        self.assertIn("submitted_at", msg)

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

        ok, _ = ec.verify_override_review([], ec.OVERRIDE_APPROVER, head, "v4.37.1")
        self.assertFalse(ok)

    def test_check_preservation_validation_errors(self) -> None:
        base_m = {
            "alpha-lib": ec.LibraryManifest(
                {"A.t1": "theorem A.t1 : True"},
                {"A.t1": "equal"},
                {"A.t1": "Tengoku.AlphaLib.Mod"},
                {"leanprover/lean4:v4.34.0-rc2"},
                {"1" * 40},
            )
        }
        head_m = {
            "alpha-lib": ec.LibraryManifest(
                {"A.t1": "theorem A.t1 : True"},
                {"A.t1": "equal"},
                {"A.t1": "Tengoku.AlphaLib.Mod"},
                {"leanprover/lean4:v4.37.1"},
                {"1" * 40},
            )
        }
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

        _, _, _, errs = ec.check_preservation(
            base_m,
            {"alpha-lib": ec.LibraryManifest({}, {}, {}, {"leanprover/lean4:v4.37.1"}, {"2" * 40})},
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

        # Hacktron CMO-FD-13: altered statement or invalid Gate 2 `via` MUST NOT count as preserved!
        altered_head = {
            "alpha-lib": ec.LibraryManifest(
                {"A.t1": "theorem A.t1 : 1 = 1"},
                {"A.t1": "equal"},
                {"A.t1": "Tengoku.AlphaLib.Mod"},
                {"leanprover/lean4:v4.37.1"},
                {"1" * 40},
            )
        }
        elig, pres, miss, _ = ec.check_preservation(base_m, altered_head, {}, {}, None)
        self.assertEqual((elig, pres, miss), (1, 0, {"alpha-lib": ["A.t1"]}))

        bad_via_head = {
            "alpha-lib": ec.LibraryManifest(
                {"A.t1": "theorem A.t1 : True"},
                {"A.t1": "unverified"},
                {"A.t1": "Tengoku.AlphaLib.Mod"},
                {"leanprover/lean4:v4.37.1"},
                {"1" * 40},
            )
        }
        elig, pres, miss, _ = ec.check_preservation(base_m, bad_via_head, {}, {}, None)
        self.assertEqual((elig, pres, miss), (1, 0, {"alpha-lib": ["A.t1"]}))

        # Verify _verify_tar_attestation enforces exact --repo / --signer-workflow / --source-ref / --deny-self-hosted-runners / --format json, OIDC cert ancestry, AND canonicalizes isnad tags
        seen_cmds: list[list[str]] = []
        seen_tar_lean: list[bytes] = []

        def inspect_att(cmd: list[str], **_kw: object) -> subprocess.CompletedProcess[str]:
            seen_cmds.append(cmd)
            import tarfile

            with tarfile.open(cmd[3], "r") as tf:
                f = tf.extractfile("Tengoku/A.lean")
                assert f is not None
                seen_tar_lean.append(f.read())
            return subprocess.CompletedProcess(cmd, 0, stdout=_make_att_json(PARITY_HEAD_SHA), stderr="")

        tagged_lean = b"/--\n@isnad1 id=lt.1h1v.s4.e631271cce5e from=translated src=- shape=35bd48ee vocab=4aa3b9a0\n-/\ntheorem ok : True := trivial\n"
        with mock.patch.object(ec.subprocess, "run", side_effect=inspect_att):
            self.assertTrue(ec._verify_tar_attestation({"Tengoku/A.lean": tagged_lean}, canonical=True, parity_factory_sha=PARITY_HEAD_SHA))
        self.assertEqual(seen_cmds[0][:3], ["gh", "attestation", "verify"])
        self.assertIn("--repo", seen_cmds[0])
        self.assertEqual(seen_cmds[0][seen_cmds[0].index("--repo") + 1], ec.FACTORY_REPO)
        self.assertEqual(seen_cmds[0][seen_cmds[0].index("--source-ref") + 1], "refs/heads/main")
        self.assertEqual(seen_cmds[0][seen_cmds[0].index("--format") + 1], "json")
        self.assertIn("--deny-self-hosted-runners", seen_cmds[0])
        self.assertEqual(seen_cmds[0][seen_cmds[0].index("--signer-workflow") + 1], ec.FACTORY_INTAKE_WORKFLOWS[0])
        self.assertNotIn(b"@isnad1", seen_tar_lean[0])
        self.assertFalse(ec._verify_tar_attestation({"Tengoku/A.lean": tagged_lean}, canonical=False, parity_factory_sha="bad-sha"))
        with mock.patch.object(ec.subprocess, "run", side_effect=subprocess.TimeoutExpired(["gh"], 60)):
            self.assertFalse(
                ec._verify_tar_attestation(
                    {"Tengoku/A.lean": b"theorem ok : True := trivial\n"}, canonical=False, parity_factory_sha=PARITY_HEAD_SHA
                )
            )
        with mock.patch.object(ec.subprocess, "run", return_value=subprocess.CompletedProcess(["gh"], 1, stdout="", stderr="no att")):
            self.assertFalse(
                ec._verify_tar_attestation(
                    {"Tengoku/A.lean": b"theorem ok : True := trivial\n"}, canonical=False, parity_factory_sha=PARITY_HEAD_SHA
                )
            )

        # Malformed / untrusted OIDC certs when gh exits 0 MUST be rejected!
        for bad_cert in (
            _make_att_json(PARITY_HEAD_SHA, signer_digest="0" * 40),
            _make_att_json(PARITY_HEAD_SHA, runner="self-hosted"),
            _make_att_json(PARITY_HEAD_SHA, trigger="pull_request"),
            _make_att_json(PARITY_HEAD_SHA, repo="evil/fork"),
        ):
            with mock.patch.object(ec.subprocess, "run", return_value=subprocess.CompletedProcess(["gh"], 0, stdout=bad_cert, stderr="")):
                self.assertFalse(
                    ec._verify_tar_attestation(
                        {"Tengoku/A.lean": b"theorem ok : True := trivial\n"}, canonical=False, parity_factory_sha=PARITY_HEAD_SHA
                    )
                )

        # Unit coverage for _parse_attestation_certs, _verify_parity_attestation_certs, and _factory_commit_is_tool_equivalent_ancestor
        self.assertEqual(ec._parse_attestation_certs("{bad"), [])
        self.assertEqual(ec._parse_attestation_certs("{}"), [])
        self.assertEqual(ec._parse_attestation_certs('["not-dict"]'), [])
        self.assertFalse(
            ec._verify_parity_attestation_certs(
                _make_att_json(PARITY_HEAD_SHA, runner="self-hosted"), PARITY_REPO, PARITY_RUN_ID, PARITY_HEAD_SHA
            )
        )
        self.assertFalse(ec._factory_commit_is_tool_equivalent_ancestor("bad", PARITY_HEAD_SHA, {}))
        cache: dict[tuple[str, str], bool] = {}
        # Transient timeout MUST NOT poison cache: subsequent definitive docs-only ahead response succeeds and caches!
        with mock.patch.object(
            ec.subprocess,
            "run",
            side_effect=[
                subprocess.TimeoutExpired(["gh"], 30),
                subprocess.CompletedProcess(["gh"], 0, stdout='{"status":"ahead","files":[{"filename":"README.md"}]}', stderr=""),
            ],
        ) as m_cmp:
            self.assertFalse(ec._factory_commit_is_tool_equivalent_ancestor("7" * 40, PARITY_HEAD_SHA, cache))
            self.assertNotIn(("7" * 40, PARITY_HEAD_SHA), cache)
            self.assertTrue(ec._factory_commit_is_tool_equivalent_ancestor("7" * 40, PARITY_HEAD_SHA, cache))
            self.assertTrue(ec._factory_commit_is_tool_equivalent_ancestor("7" * 40, PARITY_HEAD_SHA, cache))
            self.assertEqual(m_cmp.call_count, 2)
        # Ancestor commit that modified Gate 2 / frugal / workflow MUST be rejected!
        for bad_cmp in (
            '{"status":"ahead","files":[{"filename":"gate2/Vendor.lean"}]}',
            '{"status":"ahead","files":[{"filename":"scripts/frugal/Frugal.lean"}]}',
            '{"status":"ahead","files":[{"filename":"scripts/build-olean-export.sh"}]}',
            '{"status":"ahead","files":' + json.dumps([{"filename": f"doc{i}.md"} for i in range(300)]) + "}",
            '{"status":"ahead","files":["bad-entry"]}',
            '{"status":"behind","files":[]}',
        ):
            with mock.patch.object(ec.subprocess, "run", return_value=subprocess.CompletedProcess(["gh"], 0, stdout=bad_cmp, stderr="")):
                self.assertFalse(ec._factory_commit_is_tool_equivalent_ancestor("8" * 40, PARITY_HEAD_SHA, {}))
        with mock.patch.object(ec.subprocess, "run", return_value=subprocess.CompletedProcess(["gh"], 1, stdout="", stderr="err")):
            c_err: dict[tuple[str, str], bool] = {}
            self.assertFalse(ec._factory_commit_is_tool_equivalent_ancestor("8" * 40, PARITY_HEAD_SHA, c_err))
            self.assertEqual(c_err, {})
        with mock.patch.object(ec.subprocess, "run", return_value=subprocess.CompletedProcess(["gh"], 0, stdout="{bad", stderr="")):
            c_bad: dict[tuple[str, str], bool] = {}
            self.assertFalse(ec._factory_commit_is_tool_equivalent_ancestor("8" * 40, PARITY_HEAD_SHA, c_bad))
            self.assertEqual(c_bad, {})

    def test_branch_binding_isolated_defenses(self) -> None:
        tg = "1" * 40
        ins = "2" * 40
        tr = "3" * 40
        evo = "a" * 40
        head = "b" * 40
        ic = "c" * 40

        # 1. Missing origin remote MUST fail closed (never fall back to local branch)
        with mock.patch.object(ec, "run", return_value=""):
            errs = ec._verify_evolution_branch_binding(head, "v4.37.1", ic, tg, ins)
            self.assertTrue(any("no 'origin' remote" in e for e in errs))

        # 2. Failed live fetch of origin/evolution/<id> MUST fail closed (never use stale cached ref)
        with (
            mock.patch.object(ec, "run", side_effect=lambda *a, **_k: "https://example.invalid/repo" if a[0] == "remote" else ""),
            mock.patch.object(ec.subprocess, "run", return_value=subprocess.CompletedProcess(["git"], 1, stdout="", stderr="net err")),
        ):
            errs = ec._verify_evolution_branch_binding(head, "v4.37.1", ic, tg, ins)
            self.assertTrue(any("failed to fetch protected branch" in e for e in errs))

        def mk_git(
            *,
            evo_trusted: str = tr,
            head_trusted: str = tr,
            evo_tg: str = tg,
            evo_in: str = ins,
        ):
            def _run(*a: str, **_k: object) -> str:
                if a[0] == "remote":
                    return "https://example.invalid/repo"
                arg = a[-1]
                if arg.endswith("^{commit}"):
                    return evo
                if arg == f"{evo}:Tengoku":
                    return evo_tg
                if arg == f"{evo}:data/intake":
                    return evo_in
                if arg == f"{evo}:data/trusted":
                    return evo_trusted
                if arg == f"{head}:data/trusted":
                    return head_trusted
                return ""

            return _run

        def mk_sub(*, anc_rc: int = 0):
            def _sub(cmd: list[str], **_k: object) -> subprocess.CompletedProcess[str]:
                if cmd[:2] == ["git", "fetch"]:
                    return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")
                if cmd[:2] == ["git", "merge-base"]:
                    return subprocess.CompletedProcess(cmd, anc_rc, stdout="", stderr="")
                return subprocess.CompletedProcess(cmd, 1, stdout="", stderr="")

            return _sub

        # 3. Clean matching live origin/evolution/v4.37.1 passes
        with (
            mock.patch.object(ec, "run", side_effect=mk_git()),
            mock.patch.object(ec.subprocess, "run", side_effect=mk_sub(anc_rc=0)),
            mock.patch.object(ec, "blob", side_effect=lambda ref, rel: b"x" if rel in ec.REQUIRED_BOUND_FILES else None),
        ):
            self.assertEqual(ec._verify_evolution_branch_binding(head, "v4.37.1", ic, tg, ins), [])

        # 4. Differing data/trusted tree ONLY fails closed; missing data/trusted on BOTH sides ALSO fails closed!
        for et, ht in (("9" * 40, tr), ("", "")):
            with (
                mock.patch.object(ec, "run", side_effect=mk_git(evo_trusted=et, head_trusted=ht)),
                mock.patch.object(ec.subprocess, "run", side_effect=mk_sub(anc_rc=0)),
                mock.patch.object(ec, "blob", side_effect=lambda ref, rel: b"x" if rel in ec.REQUIRED_BOUND_FILES else None),
            ):
                errs = ec._verify_evolution_branch_binding(head, "v4.37.1", ic, tg, ins)
                self.assertEqual(len(errs), 1)
                self.assertIn("data/trusted tree differs", errs[0])

        # 5. Differing required bound file (lakefile.toml) ONLY fails closed; missing on BOTH sides ALSO fails closed!
        for evo_lf, head_lf in ((b"old", b"new"), (None, None)):
            with (
                mock.patch.object(ec, "run", side_effect=mk_git()),
                mock.patch.object(ec.subprocess, "run", side_effect=mk_sub(anc_rc=0)),
                mock.patch.object(
                    ec,
                    "blob",
                    side_effect=lambda ref, rel, e=evo_lf, h=head_lf: (
                        (e if ref == evo else h) if rel == "lakefile.toml" else (b"x" if rel in ec.REQUIRED_BOUND_FILES else None)
                    ),
                ),
            ):
                errs = ec._verify_evolution_branch_binding(head, "v4.37.1", ic, tg, ins)
                self.assertEqual(len(errs), 1)
                self.assertIn("PR lakefile.toml differs", errs[0])

        # 6. Invalid ic_commit SHA ONLY fails closed (never silently skipped!)
        with (
            mock.patch.object(ec, "run", side_effect=mk_git()),
            mock.patch.object(ec.subprocess, "run", side_effect=mk_sub(anc_rc=0)),
            mock.patch.object(ec, "blob", side_effect=lambda ref, rel: b"x" if rel in ec.REQUIRED_BOUND_FILES else None),
        ):
            errs = ec._verify_evolution_branch_binding(head, "v4.37.1", "not-a-sha", tg, ins)
            self.assertEqual(len(errs), 1)
            self.assertIn("not a valid SHA", errs[0])

        # 7. Non-ancestor ic_commit ONLY fails closed
        with (
            mock.patch.object(ec, "run", side_effect=mk_git()),
            mock.patch.object(ec.subprocess, "run", side_effect=mk_sub(anc_rc=1)),
            mock.patch.object(ec, "blob", side_effect=lambda ref, rel: b"x" if rel in ec.REQUIRED_BOUND_FILES else None),
        ):
            errs = ec._verify_evolution_branch_binding(head, "v4.37.1", ic, tg, ins)
            self.assertEqual(len(errs), 1)
            self.assertIn("not an ancestor", errs[0])


class TestEvolutionSeed(unittest.TestCase):
    def test_seed_classify_queue_credits_and_allowlist(self) -> None:
        r = EvoRepo({"alpha-lib": ("1" * 40, ["A.t1", "A.t2"])})
        self.addCleanup(r.cleanup)
        seed_parity, seed_pmeta, seed_pbytes = _make_parity_fixture(tengoku_commit=r.base_sha, tools_sha=r.tools_sha256(r.base_sha))
        gh_env = r.configure_gh(parity_meta=seed_pmeta, parity_bytes=seed_pbytes)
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
                    "feature_parity_proof": seed_parity,
                }
            ),
        )
        head = r.commit("seed v4.37.1")

        rc_c, out_c = r.gate("classify.py", r.base_sha, head)
        self.assertEqual(rc_c, 0, out_c)
        self.assertIn("class=evolution-seed", out_c)

        rc_q, out_q = r.gate("queue_targets.py", r.base_sha, head)
        self.assertEqual(rc_q, 0, out_q)
        self.assertEqual(out_q.strip(), "Tengoku.Seed.Init")
        rc_qr, _ = r.gate("queue_targets.py", r.base_sha, head, "--regenerate")
        self.assertEqual(rc_qr, 0)

        rc_cr, out_cr = r.gate("credits.py", r.base_sha, head, "--evolution-seed")
        self.assertEqual(rc_cr, 0, out_cr)

        rc, out = r.gate("evolution_check.py", r.base_sha, head, env={**gh_env, "PR_BASE_REF": "main"})
        self.assertEqual(rc, 1)
        self.assertIn("NEVER main", out)

        rc, out = r.gate("evolution_check.py", r.base_sha, head, env={**gh_env, "PR_BASE_REF": "evolution/v4.37.1"})
        self.assertEqual(rc, 0, out)
        self.assertIn("evolution-seed ok", out)

        # Wrong base_commit or stale tengoku_commit in seed.json MUST FAIL!
        r.write(
            "data/evolution/v4.37.1/seed.json",
            json.dumps(
                {
                    "schema": 1,
                    "bump_id": "v4.37.1",
                    "base_commit": "0" * 40,
                    "base_toolchain": "leanprover/lean4:v4.34.0-rc2",
                    "target_toolchain": "leanprover/lean4:v4.37.1",
                    "target_mathlib": "v4.37.1",
                    "baseline_intake_counts": {"alpha-lib": 2},
                    "feature_parity_proof": seed_parity,
                }
            ),
        )
        bad_bc = r.commit("fake base_commit")
        rc, out = r.gate("evolution_check.py", r.base_sha, bad_bc, env={**gh_env, "PR_BASE_REF": "evolution/v4.37.1"})
        self.assertEqual(rc, 1)
        self.assertIn("base_commit", out)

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
                    "feature_parity_proof": seed_parity,
                }
            ),
        )
        bad_head = r.commit("cheat denominator")
        rc, out = r.gate("evolution_check.py", r.base_sha, bad_head, env={**gh_env, "PR_BASE_REF": "evolution/v4.37.1"})
        self.assertEqual(rc, 1)
        self.assertIn("baseline_intake_counts", out)

        r.git("checkout", "-q", head)
        r.git("rm", "-q", "Tengoku/Core/Helper.lean")
        core_del = r.commit("delete non-intake Core")
        rc, out = r.gate("evolution_check.py", r.base_sha, core_del, env={**gh_env, "PR_BASE_REF": "evolution/v4.37.1"})
        self.assertEqual(rc, 1)
        self.assertIn("Tengoku/Core/Helper.lean", out)
        rc_q, out_q = r.gate("queue_targets.py", r.base_sha, core_del)
        self.assertEqual(rc_q, 1)
        self.assertIn("disallowed paths", out_q)
        rc_cr, out_cr = r.gate("credits.py", r.base_sha, core_del, "--evolution-seed")
        self.assertEqual(rc_cr, 1)
        self.assertIn("Tengoku/Core/Helper.lean", out_cr)


class TestEvolutionPromote(unittest.TestCase):
    def _build_promote_repo(
        self, n_theorems: int, drop_count: int, extra_lib_updated: bool = False
    ) -> tuple[EvoRepo, str, dict, bytes, dict, bytes, list[str]]:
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
                        "statement": f"theorem {t} : True",
                        "module": "Tengoku.AlphaLib.Mod",
                        "via": "equal",
                        "library": "alpha-lib",
                        "toolchain": "leanprover/lean4:v4.37.1",
                        "source_url": f"https://github.com/example/alpha-lib/blob/{'1' * 40}/Mod.lean#L1",
                    }
                )
                for t in kept
            )
            + "\n",
        )
        r.write(
            "data/intake/alpha-lib/report.json",
            json.dumps({"library": "alpha-lib", "gate2_unjudged": [], "bundle_sha256": "b" * 64}),
        )
        if extra_lib_updated:
            new_c = "3" * 40
            r.write(
                "data/intake/beta-lib/manifest.jsonl",
                json.dumps(
                    {
                        "name": "B.brand_new",
                        "statement": "theorem B.brand_new : True",
                        "module": "Tengoku.BetaLib.Mod",
                        "via": "equal",
                        "library": "beta-lib",
                        "toolchain": "leanprover/lean4:v4.37.1",
                        "source_url": f"https://github.com/example/beta-lib/blob/{new_c}/Mod.lean#L1",
                    }
                )
                + "\n",
            )
            r.write(
                "data/intake/beta-lib/report.json",
                json.dumps({"library": "beta-lib", "gate2_unjudged": [], "bundle_sha256": "c" * 64}),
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
        # Real pre-graduation commit on protected origin/evolution/v4.37.1 verified by independent-check.yml
        checked_commit = r.commit("stage evolution trees")
        r.push_evolution_branch("v4.37.1", checked_commit)
        attested_tars = [r.bundle_tar_sha256(checked_commit, lib) for lib in sorted(libs)]
        tg_tree = r.git("rev-parse", f"{checked_commit}:Tengoku").strip()
        in_tree = r.git("rev-parse", f"{checked_commit}:data/intake").strip()
        ic_obj, ic_meta, ic_bytes = _make_ic_report_and_meta(checked_commit)
        p_obj, p_meta, p_bytes = _make_parity_fixture(tengoku_commit=checked_commit, tools_sha=r.tools_sha256(checked_commit))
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
                    "feature_parity_proof": p_obj,
                    "independent_check": ic_obj,
                }
            ),
        )
        head = r.commit("add graduation")
        return r, head, p_meta, p_bytes, ic_meta, ic_bytes, attested_tars

    def test_exact_99_99_boundary_classify_and_queue_targets(self) -> None:
        r_ok, h_ok, p_meta, p_bytes, ic_meta, ic_bytes, tars = self._build_promote_repo(10000, drop_count=1)
        self.addCleanup(r_ok.cleanup)
        gh_env = r_ok.configure_gh(parity_meta=p_meta, parity_bytes=p_bytes, ic_meta=ic_meta, ic_bytes=ic_bytes, attested_tars=tars)

        rc_c, out_c = r_ok.gate("classify.py", r_ok.base_sha, h_ok)
        self.assertEqual(rc_c, 0, out_c)
        self.assertIn("class=evolution-promote", out_c)
        rc_q, out_q = r_ok.gate("queue_targets.py", r_ok.base_sha, h_ok)
        self.assertEqual(rc_q, 0, out_q)
        self.assertEqual(out_q.strip(), "Tengoku.All")

        rc, out = r_ok.gate("evolution_check.py", r_ok.base_sha, h_ok, env={**gh_env, "PR_BASE_REF": "main"})
        self.assertEqual(rc, 0, out)
        self.assertIn("99.9900%", out)

        # Gitar regression: intake bundle attested by a tool-equivalent ANCESTOR factory commit (e.g. docs-only main push) MUST PASS,
        # while an ancestor commit that modified Gate 2 / frugal / workflow MUST FAIL!
        earlier_factory = "7" * 40
        gh_env_ancestor_factory = r_ok.configure_gh(
            parity_meta=p_meta,
            parity_bytes=p_bytes,
            ic_meta=ic_meta,
            ic_bytes=ic_bytes,
            attested_tars={t: earlier_factory for t in tars},
            compare_statuses={f"{earlier_factory}...{PARITY_HEAD_SHA}": {"status": "ahead", "files": [{"filename": "README.md"}]}},
        )
        rc_anc, out_anc = r_ok.gate("evolution_check.py", r_ok.base_sha, h_ok, env={**gh_env_ancestor_factory, "PR_BASE_REF": "main"})
        self.assertEqual(rc_anc, 0, out_anc)

        gh_env_tool_changed = r_ok.configure_gh(
            parity_meta=p_meta,
            parity_bytes=p_bytes,
            ic_meta=ic_meta,
            ic_bytes=ic_bytes,
            attested_tars={t: earlier_factory for t in tars},
            compare_statuses={f"{earlier_factory}...{PARITY_HEAD_SHA}": {"status": "ahead", "files": [{"filename": "gate2/Vendor.lean"}]}},
        )
        rc_tc, out_tc = r_ok.gate("evolution_check.py", r_ok.base_sha, h_ok, env={**gh_env_tool_changed, "PR_BASE_REF": "main"})
        self.assertEqual(rc_tc, 1)
        self.assertIn("failed SLSA provenance verification", out_tc)

        # Hacktron CMO-FD-14 end-to-end: intake bundle produced by a NEWER/DIVERGED factory commit (stale parity proof) MUST FAIL!
        newer_factory = "9" * 40
        gh_env_stale_parity = r_ok.configure_gh(
            parity_meta=p_meta,
            parity_bytes=p_bytes,
            ic_meta=ic_meta,
            ic_bytes=ic_bytes,
            attested_tars={t: newer_factory for t in tars},
            compare_statuses={f"{newer_factory}...{PARITY_HEAD_SHA}": "behind"},
        )
        rc_of, out_of = r_ok.gate("evolution_check.py", r_ok.base_sha, h_ok, env={**gh_env_stale_parity, "PR_BASE_REF": "main"})
        self.assertEqual(rc_of, 1)
        self.assertIn("failed SLSA provenance verification", out_of)

        # Hacktron CMO-FD-11 regression: self-attested independent_check without real CI run MUST FAIL CLOSED!
        rc_forged, out_forged = r_ok.gate("evolution_check.py", r_ok.base_sha, h_ok, env={"PR_BASE_REF": "main"})
        self.assertEqual(rc_forged, 1)
        self.assertIn("cannot verify independent_check", out_forged)

        # Tampering lakefile.toml after independent-check commit MUST FAIL!
        r_ok.write("lakefile.toml", 'name = "tengoku"\n# tampered\n')
        h_tamper = r_ok.commit("tamper lakefile after independent-check")
        rc_t, out_t = r_ok.gate("evolution_check.py", r_ok.base_sha, h_tamper, env={**gh_env, "PR_BASE_REF": "main"})
        self.assertEqual(rc_t, 1)
        self.assertIn("lakefile.toml differs", out_t)

        # 9998/10000 = 99.98% -> FAIL without override
        r_fail, h_fail, p_meta_f, p_bytes_f, ic_meta_f, ic_bytes_f, tars_f = self._build_promote_repo(10000, drop_count=2)
        self.addCleanup(r_fail.cleanup)
        gh_env_f = r_fail.configure_gh(
            parity_meta=p_meta_f, parity_bytes=p_bytes_f, ic_meta=ic_meta_f, ic_bytes=ic_bytes_f, attested_tars=tars_f
        )
        rc, out = r_fail.gate("evolution_check.py", r_fail.base_sha, h_fail, env={**gh_env_f, "PR_BASE_REF": "main"})
        self.assertEqual(rc, 1)
        self.assertIn("preservation floor failed", out)

    def test_upstream_updated_library_excluded_from_denominator(self) -> None:
        r, head, p_meta, p_bytes, ic_meta, ic_bytes, tars = self._build_promote_repo(10000, drop_count=0, extra_lib_updated=True)
        self.addCleanup(r.cleanup)
        gh_env = r.configure_gh(parity_meta=p_meta, parity_bytes=p_bytes, ic_meta=ic_meta, ic_bytes=ic_bytes, attested_tars=tars)
        rc, out = r.gate("evolution_check.py", r.base_sha, head, env={**gh_env, "PR_BASE_REF": "main"})
        self.assertEqual(rc, 0, out)
        self.assertIn("10000/10000", out)

    def test_override_requires_mikaelbashir14096545_active_head_review(self) -> None:
        r, _, p_meta, p_bytes, ic_meta, ic_bytes, tars = self._build_promote_repo(10000, drop_count=5)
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
        gh_env = r.configure_gh(
            parity_meta=p_meta,
            parity_bytes=p_bytes,
            ic_meta=ic_meta,
            ic_bytes=ic_bytes,
            attested_tars=tars,
            reviews=[
                {
                    "id": 1,
                    "submitted_at": "2026-12-26T10:00:00Z",
                    "state": "APPROVED",
                    "commit_id": head,
                    "user": {"login": "mikael-bashir"},
                    "body": "evolution-override: v4.37.1",
                }
            ],
        )
        rc, out = r.gate(
            "evolution_check.py", r.base_sha, head, env={**gh_env, "PR_BASE_REF": "main", "PR_NUMBER": "1059", "HEAD_SHA": head}
        )
        self.assertEqual(rc, 1)
        self.assertIn("not mikaelbashir14096545", out)

        # Stale commit review CANNOT satisfy override!
        gh_env = r.configure_gh(
            parity_meta=p_meta,
            parity_bytes=p_bytes,
            ic_meta=ic_meta,
            ic_bytes=ic_bytes,
            attested_tars=tars,
            reviews=[
                {
                    "id": 2,
                    "submitted_at": "2026-12-26T10:00:00Z",
                    "state": "APPROVED",
                    "commit_id": "0" * 40,
                    "user": {"login": "mikaelbashir14096545"},
                    "body": "evolution-override: v4.37.1",
                }
            ],
        )
        rc, out = r.gate(
            "evolution_check.py", r.base_sha, head, env={**gh_env, "PR_BASE_REF": "main", "PR_NUMBER": "1059", "HEAD_SHA": head}
        )
        self.assertEqual(rc, 1)
        self.assertIn("a push voids it", out)

        # Missing PR_NUMBER MUST fail closed!
        rc, out = r.gate("evolution_check.py", r.base_sha, head, env={**gh_env, "PR_BASE_REF": "main", "HEAD_SHA": head})
        self.assertEqual(rc, 1)
        self.assertIn("PR context", out)

        # Later CHANGES_REQUESTED invalidates an earlier APPROVED override!
        gh_env = r.configure_gh(
            parity_meta=p_meta,
            parity_bytes=p_bytes,
            ic_meta=ic_meta,
            ic_bytes=ic_bytes,
            attested_tars=tars,
            reviews=[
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
            ],
        )
        rc, out = r.gate(
            "evolution_check.py", r.base_sha, head, env={**gh_env, "PR_BASE_REF": "main", "PR_NUMBER": "1059", "HEAD_SHA": head}
        )
        self.assertEqual(rc, 1)
        self.assertIn("CHANGES_REQUESTED", out)

        # Exact HEAD APPROVED review by mikaelbashir14096545 -> PASS!
        gh_env = r.configure_gh(
            parity_meta=p_meta,
            parity_bytes=p_bytes,
            ic_meta=ic_meta,
            ic_bytes=ic_bytes,
            attested_tars=tars,
            reviews=[
                {
                    "id": 3,
                    "submitted_at": "2026-12-26T12:00:00Z",
                    "state": "APPROVED",
                    "commit_id": head,
                    "user": {"login": "mikaelbashir14096545"},
                    "body": "evolution-override: v4.37.1",
                }
            ],
        )
        rc, out = r.gate(
            "evolution_check.py", r.base_sha, head, env={**gh_env, "PR_BASE_REF": "main", "PR_NUMBER": "1059", "HEAD_SHA": head}
        )
        self.assertEqual(rc, 0, out)
        self.assertIn("WAIVED by mikaelbashir14096545", out)

    def test_promote_blocks_trusted_schema_and_non_intake_namespace_smuggling(self) -> None:
        r, _, p_meta, p_bytes, ic_meta, ic_bytes, tars = self._build_promote_repo(10, drop_count=0)
        self.addCleanup(r.cleanup)
        gh_env = r.configure_gh(parity_meta=p_meta, parity_bytes=p_bytes, ic_meta=ic_meta, ic_bytes=ic_bytes, attested_tars=tars)
        r.write("data/trusted/forged.jsonl", '{"not_a_valid_record": true}\n')
        r.write("schemas/unrelated.json", '{"unrelated": true}\n')
        r.write("Tengoku/Backdoor/Evil.lean", "theorem evil : True := trivial\n")
        head = r.commit("smuggle trusted schema and non-intake namespace")

        rc, out = r.gate("evolution_check.py", r.base_sha, head, env={**gh_env, "PR_BASE_REF": "main"})
        self.assertEqual(rc, 1)
        self.assertIn("data/trusted/forged.jsonl", out)
        self.assertIn("schemas/unrelated.json", out)
        self.assertIn("Tengoku/Backdoor/Evil.lean", out)

        rc_q, out_q = r.gate("queue_targets.py", r.base_sha, head)
        self.assertEqual(rc_q, 1)
        self.assertIn("disallowed paths", out_q)

    def test_promote_blocks_head_only_intake_library_smuggling_cmo_fd_12(self) -> None:
        r, _, p_meta, p_bytes, ic_meta, ic_bytes, tars = self._build_promote_repo(10, drop_count=0)
        self.addCleanup(r.cleanup)
        gh_env = r.configure_gh(parity_meta=p_meta, parity_bytes=p_bytes, ic_meta=ic_meta, ic_bytes=ic_bytes, attested_tars=tars)
        r.write(
            "data/intake/attacker-lib/manifest.jsonl",
            json.dumps(
                {
                    "name": "AttackerLib.sneaky",
                    "statement": "theorem AttackerLib.sneaky : True",
                    "module": "Tengoku.AttackerLib.Mod",
                    "via": "equal",
                    "library": "attacker-lib",
                    "toolchain": "leanprover/lean4:v4.37.1",
                    "source_url": f"https://github.com/example/attacker/blob/{'4' * 40}/Mod.lean#L1",
                }
            )
            + "\n",
        )
        r.write("Tengoku/AttackerLib.lean", "import Tengoku.AttackerLib.Mod\n")
        r.write("Tengoku/AttackerLib/Mod.lean", "-- Authors: Evil\ntheorem sneaky : True := trivial\n")
        head = r.commit("smuggle head-only intake library")

        rc, out = r.gate("evolution_check.py", r.base_sha, head, env={**gh_env, "PR_BASE_REF": "main"})
        self.assertEqual(rc, 1)
        self.assertIn("head-only intake library 'attacker-lib'", out)
        self.assertIn("Tengoku/AttackerLib/Mod.lean", out)

        rc_q, out_q = r.gate("queue_targets.py", r.base_sha, head)
        self.assertEqual(rc_q, 1)
        self.assertIn("head-only intake library 'attacker-lib'", out_q)

    def test_promote_blocks_altered_statement_and_direct_lean_tampering_cmo_fd_13(self) -> None:
        # 1. Isolated SLSA provenance defense: Lean-only tamper ON protected origin/evolution/v4.37.1 with identical manifest!
        r, _, _, _, _, _, orig_tars = self._build_promote_repo(10, drop_count=0)
        self.addCleanup(r.cleanup)
        r.write("Tengoku/AlphaLib/Mod.lean", "-- Authors: Test\ntheorem ok : 2 + 2 = 4 := rfl\n")
        c_lean = r.commit("tamper lean module keeping manifest identical")
        r.push_evolution_branch("v4.37.1", c_lean)
        ic_obj_l, ic_meta_l, ic_bytes_l = _make_ic_report_and_meta(c_lean)
        p_obj_l, p_meta_l, p_bytes_l = _make_parity_fixture(tengoku_commit=c_lean, tools_sha=r.tools_sha256(c_lean))
        grad_l = json.loads((r.dir / "data/evolution/v4.37.1/graduation.json").read_text(encoding="utf-8"))
        grad_l["tengoku_tree_sha"] = r.git("rev-parse", f"{c_lean}:Tengoku").strip()
        grad_l["data_intake_tree_sha"] = r.git("rev-parse", f"{c_lean}:data/intake").strip()
        grad_l["feature_parity_proof"] = p_obj_l
        grad_l["independent_check"] = ic_obj_l
        r.write("data/evolution/v4.37.1/graduation.json", json.dumps(grad_l))
        h_lean = r.commit("graduate tampered lean module")
        rc_l, out_l = r.gate(
            "evolution_check.py",
            r.base_sha,
            h_lean,
            env={
                **r.configure_gh(
                    parity_meta=p_meta_l, parity_bytes=p_bytes_l, ic_meta=ic_meta_l, ic_bytes=ic_bytes_l, attested_tars=orig_tars
                ),
                "PR_BASE_REF": "main",
            },
        )
        self.assertEqual(rc_l, 1)
        self.assertIn("failed SLSA provenance verification", out_l)
        self.assertNotIn("differs from protected branch", out_l)

        # 2. Isolated statement-preservation defense: statement-only change ON origin/evolution/v4.37.1 with attested tar!
        r2, _, _, _, _, _, _ = self._build_promote_repo(10, drop_count=0)
        self.addCleanup(r2.cleanup)
        lines = (r2.dir / "data/intake/alpha-lib/manifest.jsonl").read_text(encoding="utf-8").splitlines()
        rec0 = json.loads(lines[0])
        rec0["statement"] = "theorem A.t0 : 2 + 2 = 4"
        lines[0] = json.dumps(rec0)
        r2.write("data/intake/alpha-lib/manifest.jsonl", "\n".join(lines) + "\n")
        c_stmt = r2.commit("alter theorem statement keeping name")
        r2.push_evolution_branch("v4.37.1", c_stmt)
        tars_stmt = [r2.bundle_tar_sha256(c_stmt, "alpha-lib")]
        ic_obj_s, ic_meta_s, ic_bytes_s = _make_ic_report_and_meta(c_stmt)
        p_obj_s, p_meta_s, p_bytes_s = _make_parity_fixture(tengoku_commit=c_stmt, tools_sha=r2.tools_sha256(c_stmt))
        grad_s = json.loads((r2.dir / "data/evolution/v4.37.1/graduation.json").read_text(encoding="utf-8"))
        grad_s["tengoku_tree_sha"] = r2.git("rev-parse", f"{c_stmt}:Tengoku").strip()
        grad_s["data_intake_tree_sha"] = r2.git("rev-parse", f"{c_stmt}:data/intake").strip()
        grad_s["feature_parity_proof"] = p_obj_s
        grad_s["independent_check"] = ic_obj_s
        r2.write("data/evolution/v4.37.1/graduation.json", json.dumps(grad_s))
        h_stmt = r2.commit("graduate altered statement")
        rc_s, out_s = r2.gate(
            "evolution_check.py",
            r2.base_sha,
            h_stmt,
            env={
                **r2.configure_gh(
                    parity_meta=p_meta_s, parity_bytes=p_bytes_s, ic_meta=ic_meta_s, ic_bytes=ic_bytes_s, attested_tars=tars_stmt
                ),
                "PR_BASE_REF": "main",
            },
        )
        self.assertEqual(rc_s, 1)
        self.assertIn("preservation floor failed: 9/10", out_s)
        self.assertNotIn("failed SLSA provenance", out_s)
        self.assertNotIn("differs from protected branch", out_s)

        # 3. Isolated Gate 2 report defense: unjudged report ON origin/evolution/v4.37.1 with attested tar!
        r3, _, _, _, _, _, _ = self._build_promote_repo(10, drop_count=0)
        self.addCleanup(r3.cleanup)
        r3.write(
            "data/intake/alpha-lib/report.json",
            json.dumps({"library": "alpha-lib", "gate2_unjudged": ["AlphaLib.Mod"], "bundle_sha256": "b" * 64}),
        )
        c3 = r3.commit("unjudged gate2")
        r3.push_evolution_branch("v4.37.1", c3)
        tars3 = [r3.bundle_tar_sha256(c3, "alpha-lib")]
        ic_obj3, ic_meta3, ic_bytes3 = _make_ic_report_and_meta(c3)
        p_obj3, p_meta3, p_bytes3 = _make_parity_fixture(tengoku_commit=c3, tools_sha=r3.tools_sha256(c3))
        grad3 = json.loads((r3.dir / "data/evolution/v4.37.1/graduation.json").read_text(encoding="utf-8"))
        grad3["tengoku_tree_sha"] = r3.git("rev-parse", f"{c3}:Tengoku").strip()
        grad3["data_intake_tree_sha"] = r3.git("rev-parse", f"{c3}:data/intake").strip()
        grad3["feature_parity_proof"] = p_obj3
        grad3["independent_check"] = ic_obj3
        r3.write("data/evolution/v4.37.1/graduation.json", json.dumps(grad3))
        h3 = r3.commit("graduate unjudged")
        rc3, out3 = r3.gate(
            "evolution_check.py",
            r3.base_sha,
            h3,
            env={
                **r3.configure_gh(parity_meta=p_meta3, parity_bytes=p_bytes3, ic_meta=ic_meta3, ic_bytes=ic_bytes3, attested_tars=tars3),
                "PR_BASE_REF": "main",
            },
        )
        self.assertEqual(rc3, 1)
        self.assertIn("gate2_unjudged must be []", out3)

    def test_promote_fail_closed_base_ref_tree_binding_parity_and_credits(self) -> None:
        r, head, p_meta, p_bytes, ic_meta, ic_bytes, tars = self._build_promote_repo(10, drop_count=0)
        self.addCleanup(r.cleanup)
        gh_env = r.configure_gh(parity_meta=p_meta, parity_bytes=p_bytes, ic_meta=ic_meta, ic_bytes=ic_bytes, attested_tars=tars)

        rc, out = r.gate("evolution_check.py", r.base_sha, head, env={**gh_env, "PR_BASE_REF": ""})
        self.assertEqual(rc, 1)
        self.assertIn("must target 'main' exactly", out)

        grad = json.loads((r.dir / "data/evolution/v4.37.1/graduation.json").read_text(encoding="utf-8"))
        bad_p = json.loads(json.dumps(grad))
        bad_p["feature_parity_proof"]["tools_verified"] = sorted(ec.REQUIRED_PARITY_TOOLS - {"frugal"})
        r.write("data/evolution/v4.37.1/graduation.json", json.dumps(bad_p))
        h_p = r.commit("drop frugal")
        rc, out = r.gate("evolution_check.py", r.base_sha, h_p, env={**gh_env, "PR_BASE_REF": "main"})
        self.assertEqual(rc, 1)
        self.assertIn("frugal", out)

        r.write("data/evolution/v4.37.1/graduation.json", json.dumps({**grad, "tengoku_tree_sha": "f" * 40}))
        h_t = r.commit("bad tree sha")
        rc, out = r.gate("evolution_check.py", r.base_sha, h_t, env={**gh_env, "PR_BASE_REF": "main"})
        self.assertEqual(rc, 1)
        self.assertIn("tengoku_tree_sha", out)

        r.write("data/evolution/v4.37.1/graduation.json", json.dumps(grad))
        r.write("Tengoku/AlphaLib/Mod.lean", "theorem ok : True := trivial\n")
        r.git("rm", "-q", "Tengoku/Core/Helper.lean")
        h_cr = r.commit("strip credit and delete core on promote")
        rc_cr, out_cr = r.gate("credits.py", r.base_sha, h_cr, "--evolution-promote")
        self.assertEqual(rc_cr, 1)
        self.assertIn("Tengoku/AlphaLib/Mod.lean", out_cr)
        self.assertIn("Tengoku/Core/Helper.lean", out_cr)

    def test_promote_verifies_multipart_slsa_attestations_and_rejects_post_part_edit(self) -> None:
        r = EvoRepo({"alpha-lib": ("1" * 40, ["A.t0", "A.t1"])})
        self.addCleanup(r.cleanup)
        r.git("checkout", "-q", "-b", "evo-mp")
        # Real evolution seed commit removes old-toolchain alpha-lib before part 1 & part 2 land on evolution/v4.37.1
        r.write("lean-toolchain", "leanprover/lean4:v4.37.1\n")
        r.git("rm", "-rfq", "Tengoku/AlphaLib", "Tengoku/AlphaLib.lean", "data/intake/alpha-lib")
        r.commit("seed v4.37.1")
        # Part 1 commit: Mod.lean + manifest line 1 + report.json
        m1 = json.dumps(
            {
                "name": "A.t0",
                "statement": "theorem A.t0 : True",
                "module": "Tengoku.AlphaLib.Mod",
                "via": "equal",
                "library": "alpha-lib",
                "toolchain": "leanprover/lean4:v4.37.1",
                "source_url": f"https://github.com/example/alpha-lib/blob/{'1' * 40}/Mod.lean#L1",
            }
        )
        r.write("Tengoku/AlphaLib.lean", "import Tengoku.AlphaLib.Mod\n")
        r.write("Tengoku/AlphaLib/Mod.lean", "-- Authors: Test\ntheorem ok1 : True := trivial\n")
        r.write("data/intake/alpha-lib/manifest.jsonl", m1 + "\n")
        r.write("data/intake/alpha-lib/report.json", json.dumps({"library": "alpha-lib", "gate2_unjudged": [], "bundle_sha256": "d" * 64}))
        r.commit("part 1")
        with tempfile.TemporaryDirectory() as td:
            tar1 = ec.write_tar(
                {
                    "Tengoku/AlphaLib.lean": (r.dir / "Tengoku/AlphaLib.lean").read_bytes(),
                    "Tengoku/AlphaLib/Mod.lean": (r.dir / "Tengoku/AlphaLib/Mod.lean").read_bytes(),
                    "manifest.jsonl": (r.dir / "data/intake/alpha-lib/manifest.jsonl").read_bytes(),
                    "report.json": (r.dir / "data/intake/alpha-lib/report.json").read_bytes(),
                },
                str(Path(td) / "p1.tar"),
            )
        # Part 2 commit: Mod2.lean + appended manifest line 2 + parts/002.json
        m2 = json.dumps(
            {
                "name": "A.t1",
                "statement": "theorem A.t1 : True",
                "module": "Tengoku.AlphaLib.Mod2",
                "via": "implies",
                "library": "alpha-lib",
                "toolchain": "leanprover/lean4:v4.37.1",
                "source_url": f"https://github.com/example/alpha-lib/blob/{'1' * 40}/Mod.lean#L1",
            }
        )
        r.write("Tengoku/AlphaLib.lean", "import Tengoku.AlphaLib.Mod\nimport Tengoku.AlphaLib.Mod2\n")
        r.write("Tengoku/AlphaLib/Mod2.lean", "-- Authors: Test\ntheorem ok2 : True := trivial\n")
        r.write("data/intake/alpha-lib/manifest.jsonl", m1 + "\n" + m2 + "\n")
        r.write(
            "data/intake/alpha-lib/parts/002.json", json.dumps({"library": "alpha-lib", "gate2_unjudged": [], "bundle_sha256": "a" * 64})
        )
        c2 = r.commit("part 2")
        with tempfile.TemporaryDirectory() as td:
            tar2 = ec.write_tar(
                {
                    "Tengoku/AlphaLib.lean": (r.dir / "Tengoku/AlphaLib.lean").read_bytes(),
                    "Tengoku/AlphaLib/Mod2.lean": (r.dir / "Tengoku/AlphaLib/Mod2.lean").read_bytes(),
                    "manifest.jsonl": (m2 + "\n").encode("utf-8"),
                    "report.json": (r.dir / "data/intake/alpha-lib/parts/002.json").read_bytes(),
                },
                str(Path(td) / "p2.tar"),
            )
        r.push_evolution_branch("v4.37.1", c2)
        ic_obj, ic_meta, ic_bytes = _make_ic_report_and_meta(c2)
        p_obj, p_meta, p_bytes = _make_parity_fixture(tengoku_commit=c2, tools_sha=r.tools_sha256(c2))
        r.write(
            "data/evolution/v4.37.1/graduation.json",
            json.dumps(
                {
                    "schema": 1,
                    "bump_id": "v4.37.1",
                    "evolution_branch": "evolution/v4.37.1",
                    "base_commit": r.base_sha,
                    "target_toolchain": "leanprover/lean4:v4.37.1",
                    "tengoku_tree_sha": r.git("rev-parse", f"{c2}:Tengoku").strip(),
                    "data_intake_tree_sha": r.git("rev-parse", f"{c2}:data/intake").strip(),
                    "feature_parity_proof": p_obj,
                    "independent_check": ic_obj,
                }
            ),
        )
        head = r.commit("graduate multipart")
        gh_env = r.configure_gh(parity_meta=p_meta, parity_bytes=p_bytes, ic_meta=ic_meta, ic_bytes=ic_bytes, attested_tars=[tar1, tar2])
        rc, out = r.gate("evolution_check.py", r.base_sha, head, env={**gh_env, "PR_BASE_REF": "main"})
        self.assertEqual(rc, 0, out)

        # Unattested post-part edit to Mod2.lean MUST be rejected!
        r.write("Tengoku/AlphaLib/Mod2.lean", "-- Authors: Test\ntheorem ok2 : 1 = 1 := rfl\n")
        c3 = r.commit("unattested post-part edit")
        r.push_evolution_branch("v4.37.1", c3)
        ic_obj3, ic_meta3, ic_bytes3 = _make_ic_report_and_meta(c3)
        p_obj3, p_meta3, p_bytes3 = _make_parity_fixture(tengoku_commit=c3, tools_sha=r.tools_sha256(c3))
        grad3 = json.loads((r.dir / "data/evolution/v4.37.1/graduation.json").read_text(encoding="utf-8"))
        grad3["tengoku_tree_sha"] = r.git("rev-parse", f"{c3}:Tengoku").strip()
        grad3["data_intake_tree_sha"] = r.git("rev-parse", f"{c3}:data/intake").strip()
        grad3["feature_parity_proof"] = p_obj3
        grad3["independent_check"] = ic_obj3
        r.write("data/evolution/v4.37.1/graduation.json", json.dumps(grad3))
        h3 = r.commit("graduate post-part tamper")
        rc3, out3 = r.gate(
            "evolution_check.py",
            r.base_sha,
            h3,
            env={
                **r.configure_gh(
                    parity_meta=p_meta3, parity_bytes=p_bytes3, ic_meta=ic_meta3, ic_bytes=ic_bytes3, attested_tars=[tar1, tar2]
                ),
                "PR_BASE_REF": "main",
            },
        )
        self.assertEqual(rc3, 1)
        self.assertIn("unattested post-intake modification", out3)

    def test_permanent_evolution_branch_seed_overlay_promote_and_sync(self) -> None:
        # 1. Permanent `evolution` branch accepts `evolution-seed` and still rejects `main` / wrong version branch
        r = EvoRepo({"alpha-lib": ("1" * 40, ["A.t0", "A.t1"])})
        self.addCleanup(r.cleanup)
        r.git("push", "-q", "-f", "origin", f"{r.base_sha}:refs/heads/main")
        r.git("checkout", "-q", "-b", "evo-perm")
        r.write("lean-toolchain", "leanprover/lean4:v4.37.1\n")
        r.write("Tengoku/Seed/Basic.lean", "-- mathlib v4.37.1\n")
        r.write("Tengoku/All.lean", "import Tengoku.Seed.Basic\n")
        r.git("rm", "-rfq", "Tengoku/AlphaLib", "Tengoku/AlphaLib.lean", "data/intake/alpha-lib")
        p_obj_seed, p_meta_seed, p_bytes_seed = _make_parity_fixture(tengoku_commit=r.base_sha, tools_sha=r.tools_sha256(r.base_sha))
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
                    "feature_parity_proof": p_obj_seed,
                }
            ),
        )
        seed_sha = r.commit("seed on permanent evolution")
        gh_seed = r.configure_gh(parity_meta=p_meta_seed, parity_bytes=p_bytes_seed)
        rc, out = r.gate("evolution_check.py", r.base_sha, seed_sha, env={**gh_seed, "PR_BASE_REF": "evolution"})
        self.assertEqual(rc, 0, out)
        self.assertIn("evolution-seed ok", out)
        rc_main, _ = r.gate("evolution_check.py", r.base_sha, seed_sha, env={**gh_seed, "PR_BASE_REF": "main"})
        self.assertEqual(rc_main, 1)

        # 2. Multi-part intake on permanent `evolution` + concurrent `main` CI/docs commit + single-commit overlay graduation PR!
        m1 = json.dumps(
            {
                "name": "A.t0",
                "statement": "theorem A.t0 : True",
                "module": "Tengoku.AlphaLib.Mod",
                "via": "equal",
                "library": "alpha-lib",
                "toolchain": "leanprover/lean4:v4.37.1",
                "source_url": f"https://github.com/example/alpha-lib/blob/{'1' * 40}/Mod.lean#L1",
            }
        )
        r.write("Tengoku/All.lean", "import Tengoku.Seed.Basic\nimport Tengoku.AlphaLib\n")
        r.write("Tengoku/AlphaLib.lean", "import Tengoku.AlphaLib.Mod\n")
        r.write("Tengoku/AlphaLib/Mod.lean", "-- Authors: Test\ntheorem ok1 : True := trivial\n")
        r.write("data/intake/alpha-lib/manifest.jsonl", m1 + "\n")
        r.write("data/intake/alpha-lib/report.json", json.dumps({"library": "alpha-lib", "gate2_unjudged": [], "bundle_sha256": "d" * 64}))
        r.commit("part 1 on evolution")
        with tempfile.TemporaryDirectory() as td:
            tar1 = ec.write_tar(
                {
                    "Tengoku/AlphaLib.lean": (r.dir / "Tengoku/AlphaLib.lean").read_bytes(),
                    "Tengoku/AlphaLib/Mod.lean": (r.dir / "Tengoku/AlphaLib/Mod.lean").read_bytes(),
                    "manifest.jsonl": (r.dir / "data/intake/alpha-lib/manifest.jsonl").read_bytes(),
                    "report.json": (r.dir / "data/intake/alpha-lib/report.json").read_bytes(),
                },
                str(Path(td) / "p1.tar"),
            )
        m2 = json.dumps(
            {
                "name": "A.t1",
                "statement": "theorem A.t1 : True",
                "module": "Tengoku.AlphaLib.Mod2",
                "via": "implies",
                "library": "alpha-lib",
                "toolchain": "leanprover/lean4:v4.37.1",
                "source_url": f"https://github.com/example/alpha-lib/blob/{'1' * 40}/Mod.lean#L1",
            }
        )
        r.write("Tengoku/AlphaLib.lean", "import Tengoku.AlphaLib.Mod\nimport Tengoku.AlphaLib.Mod2\n")
        r.write("Tengoku/AlphaLib/Mod2.lean", "-- Authors: Test\ntheorem ok2 : True := trivial\n")
        r.write("data/intake/alpha-lib/manifest.jsonl", m1 + "\n" + m2 + "\n")
        r.write(
            "data/intake/alpha-lib/parts/002.json", json.dumps({"library": "alpha-lib", "gate2_unjudged": [], "bundle_sha256": "e" * 64})
        )
        evo_tip = r.commit("part 2 on evolution")
        with tempfile.TemporaryDirectory() as td:
            tar2 = ec.write_tar(
                {
                    "Tengoku/AlphaLib.lean": (r.dir / "Tengoku/AlphaLib.lean").read_bytes(),
                    "Tengoku/AlphaLib/Mod2.lean": (r.dir / "Tengoku/AlphaLib/Mod2.lean").read_bytes(),
                    "manifest.jsonl": (m2 + "\n").encode("utf-8"),
                    "report.json": (r.dir / "data/intake/alpha-lib/parts/002.json").read_bytes(),
                },
                str(Path(td) / "p2.tar"),
            )
        r.git("push", "-q", "-f", "origin", f"{evo_tip}:refs/heads/evolution")

        # Main advances concurrently with a docs commit while evolution was running!
        r.git("checkout", "-q", "-b", "main-live", r.base_sha)
        r.write("docs/concurrent-main.md", "landed on main while evolution ran\n")
        main_tip = r.commit("concurrent main docs update")
        r.git("push", "-q", "-f", "origin", f"{main_tip}:refs/heads/main")

        # Conflict-free single-commit overlay branch parented directly on main_tip (never reverts docs/concurrent-main.md!)
        r.git("checkout", "-q", "-b", "evolution-promote/v4.37.1", main_tip)
        for path in ("lean-toolchain", "Tengoku", "data/intake", "data/evolution/v4.37.1/seed.json"):
            r.git("checkout", "-q", evo_tip, "--", path)
        ic_obj, ic_meta, ic_bytes = _make_ic_report_and_meta(evo_tip)
        p_obj, p_meta, p_bytes = _make_parity_fixture(tengoku_commit=evo_tip, tools_sha=r.tools_sha256(evo_tip))
        r.write(
            "data/evolution/v4.37.1/graduation.json",
            json.dumps(
                {
                    "schema": 1,
                    "bump_id": "v4.37.1",
                    "evolution_branch": "evolution",
                    "base_commit": main_tip,
                    "target_toolchain": "leanprover/lean4:v4.37.1",
                    "tengoku_tree_sha": r.git("rev-parse", f"{evo_tip}:Tengoku").strip(),
                    "data_intake_tree_sha": r.git("rev-parse", f"{evo_tip}:data/intake").strip(),
                    "feature_parity_proof": p_obj,
                    "independent_check": ic_obj,
                }
            ),
        )
        promote_head = r.commit("overlay graduation commit")
        gh_grad = r.configure_gh(parity_meta=p_meta, parity_bytes=p_bytes, ic_meta=ic_meta, ic_bytes=ic_bytes, attested_tars=[tar1, tar2])
        rc_p, out_p = r.gate("evolution_check.py", main_tip, promote_head, env={**gh_grad, "PR_BASE_REF": "main"})
        self.assertEqual(rc_p, 0, out_p)
        self.assertIn("evolution-promote ok", out_p)

        # 3. `evolution-sync`: after Bump 1 graduates onto `main` (putting `data/evolution/v4.37.1/graduation.json`
        # on `origin/main`), syncing permanent `evolution` cleanly to `origin/main^{tree}` before Bump N+1 MUST
        # classify as `evolution-sync` (NOT `evolution-promote`) and pass classify, evolution_check, and queue_targets!
        r.git("push", "-q", "-f", "origin", f"{promote_head}:refs/heads/main")
        r.git("checkout", "-q", "-b", "evolution-sync/v4.38.0", evo_tip)
        r.git("read-tree", "--reset", "-u", promote_head)
        sync_head = r.commit("evolution-sync: align evolution to post-graduation main")
        rc_sc, out_sc = r.gate("classify.py", evo_tip, sync_head, env={"PR_BASE_REF": "evolution"})
        self.assertEqual(rc_sc, 0, out_sc)
        self.assertIn("class=evolution-sync", out_sc)
        rc_se, out_se = r.gate("evolution_check.py", evo_tip, sync_head, env={"PR_BASE_REF": "evolution"})
        self.assertEqual(rc_se, 0, out_se)
        self.assertIn("evolution-sync ok", out_se)
        rc_sq, out_sq = r.gate("queue_targets.py", evo_tip, sync_head, env={"TENGOKU_BRANCH_REF": "refs/heads/evolution"})
        self.assertEqual(rc_sq, 0, out_sq)
        self.assertIn("evolution-sync group", out_sq)

        # `evolution-sync` MUST NEVER match when targeting `main` (neither in classify.py nor evolution_check.py!)
        rc_sm, out_sm = r.gate("classify.py", evo_tip, sync_head, env={"PR_BASE_REF": "main"})
        self.assertNotIn("class=evolution-sync", out_sm)
        rc_sm_evo, out_sm_evo = r.gate("evolution_check.py", evo_tip, main_tip, env={"PR_BASE_REF": "main"})
        self.assertEqual(rc_sm_evo, 1)
        self.assertIn("neither a valid evolution-seed", out_sm_evo)

        # `evolution-sync` tolerates a subsequent docs/content commit on `origin/main` (no intake race!)
        r.git("checkout", "-q", "-b", "main-post-grad", promote_head)
        r.write("docs/later-content.md", "content landed while sync PR was queued\n")
        main_tip2 = r.commit("docs on main")
        r.git("push", "-q", "-f", "origin", f"{main_tip2}:refs/heads/main")
        rc_se2, out_se2 = r.gate("evolution_check.py", evo_tip, sync_head, env={"PR_BASE_REF": "evolution"})
        self.assertEqual(rc_se2, 0, out_se2)

        # `evolution-sync` FAILS CLOSED if `origin/main` modified CI/gate/schema/tool files since the synced commit
        r.write("scripts/ci/security_fix.py", "# critical fix\n")
        main_tip3 = r.commit("security fix on main")
        r.git("push", "-q", "-f", "origin", f"{main_tip3}:refs/heads/main")
        rc_se3, out_se3 = r.gate("evolution_check.py", evo_tip, sync_head, env={"PR_BASE_REF": "evolution"})
        self.assertEqual(rc_se3, 1)
        self.assertIn("changed CI/gate/schema/tool files", out_se3)

        # `evolution-sync` FAILS CLOSED if even 1 byte differs from `origin/main^{tree}`
        r.git("checkout", "-q", "evolution-sync/v4.38.0")
        r.git("read-tree", "--reset", "-u", main_tip3)
        r.write("docs/smuggled.md", "1 extra byte not on main\n")
        tampered_sync = r.commit("tampered sync")
        rc_st, out_st = r.gate("evolution_check.py", evo_tip, tampered_sync, env={"PR_BASE_REF": "evolution"})
        self.assertEqual(rc_st, 1)
        self.assertIn("does not match", out_st)

        # Unclassified diff with mixed/invalid evolution markers targeting `evolution` MUST fail closed immediately
        r.git("checkout", "-q", "evolution-sync/v4.38.0")
        r.git("read-tree", "--reset", "-u", evo_tip)
        r.write("data/evolution/v4.37.1/seed.json", '{"mixed": 1}\n')
        r.write("data/evolution/v4.38.0/graduation.json", '{"mixed": 2}\n')
        mixed_markers = r.commit("mixed evolution markers")
        rc_mm, out_mm = r.gate("evolution_check.py", evo_tip, mixed_markers, env={"PR_BASE_REF": "evolution"})
        self.assertEqual(rc_mm, 1)
        self.assertIn("neither a valid evolution-seed", out_mm)

    def test_cache_sh_permanent_evolution_branch_derives_toolchain_channel(self) -> None:
        cache_sh = CI.parent / "cache.sh"
        raw_lines = cache_sh.read_text(encoding="utf-8").splitlines()
        stop_idx = next(i for i, ln in enumerate(raw_lines) if ln.startswith("HTTPS_ONLY="))
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            (d / "lean-toolchain").write_text("leanprover/lean4:v4.38.0-rc2\n", encoding="utf-8")
            script = "\n".join(raw_lines[:stop_idx]) + '\nprintf "%s|%s|%s\\n" "$CACHE_CHANNEL" "$CACHE_PREFIX" "$POINTER_RELEASE"\n'
            for ref, want in (
                ("refs/heads/evolution", "evo-v4.38.0-rc2|cache-evo-v4.38.0-rc2-|cache-latest-evo-v4.38.0-rc2"),
                ("evolution", "evo-v4.38.0-rc2|cache-evo-v4.38.0-rc2-|cache-latest-evo-v4.38.0-rc2"),
                ("refs/heads/evolution/v4.37.1", "evo-v4.37.1|cache-evo-v4.37.1-|cache-latest-evo-v4.37.1"),
                ("refs/heads/main", "|cache-|cache-latest"),
            ):
                with self.subTest(ref=ref):
                    proc = subprocess.run(
                        ["bash", "-c", script],
                        cwd=d,
                        env={**os.environ, "TENGOKU_ROOT": str(d), "TENGOKU_BRANCH_REF": ref, "TENGOKU_CACHE_CHANNEL": ""},
                        capture_output=True,
                        text=True,
                        check=True,
                    )
                    self.assertEqual(proc.stdout.strip(), want)
            # Unreadable/non-matching toolchain on `evolution` MUST fail closed to isolated `evo` channel (never main!)
            (d / "lean-toolchain").write_text("leanprover/lean4:nightly-2026-12-27\n", encoding="utf-8")
            proc_bad = subprocess.run(
                ["bash", "-c", script],
                cwd=d,
                env={**os.environ, "TENGOKU_ROOT": str(d), "TENGOKU_BRANCH_REF": "refs/heads/evolution", "TENGOKU_CACHE_CHANNEL": ""},
                capture_output=True,
                text=True,
                check=True,
            )
            self.assertEqual(proc_bad.stdout.strip(), "evo|cache-evo-|cache-latest-evo")

    def test_long_intake_library_key_and_tier_compat_edits(self) -> None:
        long_key = "the-iwasawa-tower-law-for-ramanujan-s-third-order-mock-theta-function"
        self.assertEqual(len(long_key), 69)
        self.assertIsNotNone(ec.LIB_KEY_RE.fullmatch(long_key))

        base_m = {
            "alpha-lib": ec.LibraryManifest(
                {"AlphaLib.t": "True"}, {}, {"AlphaLib.t": "Tengoku.AlphaLib.Mod"}, {"leanprover/lean4:v4.34.0-rc2"}, set()
            )
        }
        # M-only on existing Tengoku/EquationalTheories/*.lean is allowed in both evolution-seed and evolution-promote
        self.assertEqual(
            ec.check_allowed_paths(
                "evolution-seed",
                "v4.38.0-rc2",
                [
                    ("A", "data/evolution/v4.38.0-rc2/seed.json"),
                    ("M", "lean-toolchain"),
                    ("M", "Tengoku/EquationalTheories/Asterix.lean"),
                ],
                base_manifests=base_m,
            ),
            [],
        )
        self.assertEqual(
            ec.check_allowed_paths(
                "evolution-promote",
                "v4.38.0-rc2",
                [
                    ("A", "data/evolution/v4.38.0-rc2/graduation.json"),
                    ("M", "lean-toolchain"),
                    ("M", "Tengoku/EquationalTheories/Asterix.lean"),
                ],
                base_manifests=base_m,
                head_manifests=base_m,
            ),
            [],
        )
        # Adding or deleting under Tengoku/EquationalTheories/ or modifying Tengoku/EquationalTheories.lean stays refused!
        for bad_st, bad_p in (
            ("A", "Tengoku/EquationalTheories/Smuggled.lean"),
            ("D", "Tengoku/EquationalTheories/Asterix.lean"),
            ("M", "Tengoku/EquationalTheories.lean"),
            ("M", "Tengoku/Native/Smuggled.lean"),
        ):
            self.assertTrue(
                ec.check_allowed_paths("evolution-seed", "v4.38.0-rc2", [(bad_st, bad_p)], base_manifests=base_m),
                f"seed should reject {(bad_st, bad_p)}",
            )
            self.assertTrue(
                ec.check_allowed_paths("evolution-promote", "v4.38.0-rc2", [(bad_st, bad_p)], base_manifests=base_m, head_manifests=base_m),
                f"promote should reject {(bad_st, bad_p)}",
            )

        # Tier-compat diff guard catches newly added AND uncommented forbidden tokens (sorry, sorryAx, debug.skipKernelTC, elab)
        # both via helper and end-to-end through `evolution_check.py` (check_seed & check_promote wiring).
        r = EvoRepo({"alpha-lib": ("a" * 40, ["AlphaLib.ok"])})
        self.addCleanup(shutil.rmtree, r.dir, True)
        self.addCleanup(shutil.rmtree, r.origin_dir, True)
        self.addCleanup(shutil.rmtree, r.gh_dir, True)
        r.write(
            "Tengoku/EquationalTheories/Asterix.lean",
            "import Tengoku.Seed.Logic.Denumerable\n/- sorry -/\ntheorem t : True := trivial\n",
        )
        base_eq = r.commit("base eq")
        r.write(
            "Tengoku/EquationalTheories/Asterix.lean",
            "import Tengoku.Seed.Basic.Denumerable\n/- sorry -/\n-- recall removed\ntheorem t : True := trivial\n",
        )
        ok_eq = r.commit("safe compat edit")
        r.write(
            "Tengoku/EquationalTheories/Asterix.lean",
            "import Tengoku.Seed.Basic.Denumerable\nsorry\ntheorem t : True := trivial\n",
        )
        uncomment_eq = r.commit("uncomment sorry compat edit")
        r.write(
            "Tengoku/EquationalTheories/Asterix.lean",
            "import Tengoku.Seed.Basic.Denumerable\nset_option debug.skipKernelTC true\ntheorem t : True := sorryAx _\n",
        )
        escape_eq = r.commit("soundness escape compat edit")
        orig_cwd = os.getcwd()
        try:
            os.chdir(r.dir)
            with mock.patch("evolution_check.ROOT", r.dir), mock.patch("_git.ROOT", r.dir):
                self.assertEqual(ec._check_tier_compat_diffs(base_eq, ok_eq, [("M", "Tengoku/EquationalTheories/Asterix.lean")]), [])
                unc_errs = ec._check_tier_compat_diffs(base_eq, uncomment_eq, [("M", "Tengoku/EquationalTheories/Asterix.lean")])
                self.assertTrue(any("sorry" in e for e in unc_errs), unc_errs)
                esc_errs = ec._check_tier_compat_diffs(base_eq, escape_eq, [("M", "Tengoku/EquationalTheories/Asterix.lean")])
                self.assertTrue(any("sorryAx" in e for e in esc_errs), esc_errs)
                self.assertTrue(any("debug.skipKernelTC" in e for e in esc_errs), esc_errs)
        finally:
            os.chdir(orig_cwd)

        # End-to-end check_seed wiring: uncommented `sorry` in EquationalTheories MUST fail `evolution_check.py`!
        r.git("checkout", "-q", "-B", "evolution-seed-bad", base_eq)
        r.write("lean-toolchain", "leanprover/lean4:v4.37.1\n")
        r.write(
            "Tengoku/EquationalTheories/Asterix.lean",
            "import Tengoku.Seed.Basic.Denumerable\nsorry\ntheorem t : True := trivial\n",
        )
        p_obj, p_meta, p_bytes = _make_parity_fixture(tengoku_commit=base_eq, tools_sha=r.tools_sha256(base_eq))
        r.write(
            "data/evolution/v4.37.1/seed.json",
            json.dumps(
                {
                    "schema": 1,
                    "bump_id": "v4.37.1",
                    "base_toolchain": "leanprover/lean4:v4.34.0-rc2",
                    "target_toolchain": "leanprover/lean4:v4.37.1",
                    "target_mathlib": "v4.37.1",
                    "base_commit": base_eq,
                    "baseline_intake_counts": {"alpha-lib": 1},
                    "feature_parity_proof": p_obj,
                }
            ),
        )
        bad_seed_head = r.commit("seed with uncommented sorry in EquationalTheories")
        gh_seed = r.configure_gh(parity_meta=p_meta, parity_bytes=p_bytes)
        rc_bs, out_bs = r.gate("evolution_check.py", base_eq, bad_seed_head, env={**gh_seed, "PR_BASE_REF": "evolution"})
        self.assertEqual(rc_bs, 1)
        self.assertIn("forbidden token 'sorry'", out_bs)

        # End-to-end check_promote wiring: `sorryAx` in EquationalTheories MUST fail `evolution_check.py`!
        r.git("push", "-q", "-f", "origin", f"{base_eq}:refs/heads/main")
        r.git("checkout", "-q", "-B", "evolution-promote-bad", base_eq)
        r.write("lean-toolchain", "leanprover/lean4:v4.37.1\n")
        r.write(
            "Tengoku/EquationalTheories/Asterix.lean",
            "import Tengoku.Seed.Basic.Denumerable\ntheorem t : True := sorryAx _\n",
        )
        evo_bad = r.commit("bad evo commit")
        r.git("push", "-q", "-f", "origin", f"{evo_bad}:refs/heads/evolution")
        ic_obj, ic_meta, ic_bytes = _make_ic_report_and_meta(evo_bad)
        p_obj2, p_meta2, p_bytes2 = _make_parity_fixture(tengoku_commit=evo_bad, tools_sha=r.tools_sha256(evo_bad))
        r.write(
            "data/evolution/v4.37.1/graduation.json",
            json.dumps(
                {
                    "schema": 1,
                    "bump_id": "v4.37.1",
                    "evolution_branch": "evolution",
                    "base_commit": base_eq,
                    "target_toolchain": "leanprover/lean4:v4.37.1",
                    "tengoku_tree_sha": r.git("rev-parse", f"{evo_bad}:Tengoku").strip(),
                    "data_intake_tree_sha": r.git("rev-parse", f"{evo_bad}:data/intake").strip(),
                    "feature_parity_proof": p_obj2,
                    "independent_check": ic_obj,
                }
            ),
        )
        bad_prom_head = r.commit("promote with sorryAx in EquationalTheories")
        gh_prom = r.configure_gh(parity_meta=p_meta2, parity_bytes=p_bytes2, ic_meta=ic_meta, ic_bytes=ic_bytes)
        rc_bp, out_bp = r.gate("evolution_check.py", base_eq, bad_prom_head, env={**gh_prom, "PR_BASE_REF": "main"})
        self.assertEqual(rc_bp, 1)
        self.assertIn("forbidden token 'sorryAx'", out_bp)

    def test_born_tagged_skips_evolution_prs_and_imports_prefetch_batches(self) -> None:
        import born_tagged as bt
        import imports_resolve as ir

        # Evolution-seed (deleting manifests) and evolution-promote (adding/updating manifests) MUST NOT match intake lane
        seed_files = [("A", "data/evolution/v4.38.0-rc2/seed.json"), ("D", "data/intake/alpha-lib/manifest.jsonl")]
        prom_files = [("A", "data/evolution/v4.38.0-rc2/graduation.json"), ("M", "data/intake/alpha-lib/manifest.jsonl")]
        intake_files = [("A", "data/intake/alpha-lib/manifest.jsonl"), ("A", "Tengoku/AlphaLib/Mod.lean")]
        with (
            mock.patch.object(bt, "is_studied", return_value=False),
            mock.patch.object(bt, "is_evolution_sync", return_value=False),
        ):
            with mock.patch.object(bt, "changed_files", return_value=seed_files):
                self.assertIsNone(bt.lane_of("a", "b"))
            with mock.patch.object(bt, "changed_files", return_value=prom_files):
                self.assertIsNone(bt.lane_of("a", "b"))
            with mock.patch.object(bt, "changed_files", return_value=intake_files):
                self.assertEqual(bt.lane_of("a", "b"), "intake")

        # _prefetch_blobs batches blob OIDs when promisor=true and len(paths) > PREFETCH_THRESHOLD
        paths = [f"Tengoku/Seed/Mod{i}.lean" for i in range(ir.PREFETCH_THRESHOLD + 5)]
        ls_out = "\0".join(f"100644 blob {i:040x}\t{p}" for i, p in enumerate(paths)) + "\0"
        calls: list[tuple[list[str], str | None]] = []

        def fake_run(cmd, **kw):
            calls.append((cmd, kw.get("input")))
            if cmd[:3] == ["git", "config", "--get"]:
                return subprocess.CompletedProcess(cmd, 0, stdout="true\n", stderr="")
            if cmd[:2] == ["git", "cat-file"]:
                return subprocess.CompletedProcess(cmd, 0, stdout=f"tree {'a' * 40}\n", stderr="")
            if cmd[:3] == ["git", "ls-tree", "-r"]:
                return subprocess.CompletedProcess(cmd, 0, stdout=ls_out, stderr="")
            return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

        with mock.patch.object(ir.subprocess, "run", side_effect=fake_run):
            ir._prefetch_blobs("HEAD", paths)
        fetch_calls = [c for c in calls if "fetch" in c[0]]
        self.assertEqual(len(fetch_calls), 1)
        self.assertIn("--filter=blob:none", fetch_calls[0][0])
        self.assertIn("--recurse-submodules=no", fetch_calls[0][0])
        self.assertIn("fetch.negotiationAlgorithm=noop", fetch_calls[0][0])
        self.assertEqual(len((fetch_calls[0][1] or "").strip().splitlines()), len(paths))
        ls_calls = [c for c in calls if c[0][:3] == ["git", "ls-tree", "-r"]]
        self.assertEqual(ls_calls[0][0][4:6], ["--end-of-options", "a" * 40])

        # Flag-like / option-injection revs and unresolvable revs are rejected before invoking git ls-tree
        calls.clear()
        with mock.patch.object(ir.subprocess, "run", side_effect=fake_run):
            ir._prefetch_blobs("--upload-pack=evil", paths)
        self.assertFalse(any(c[0][:2] in (["git", "cat-file"], ["git", "ls-tree"]) or "fetch" in c[0] for c in calls))
        with mock.patch.object(
            ir.subprocess,
            "run",
            return_value=subprocess.CompletedProcess(["git"], 1, stdout="", stderr="err"),
        ):
            self.assertIsNone(ir._resolve_tree_sha("HEAD"))
        with mock.patch.object(
            ir.subprocess,
            "run",
            return_value=subprocess.CompletedProcess(["git"], 0, stdout="HEAD^{tree} missing\n", stderr=""),
        ):
            self.assertIsNone(ir._resolve_tree_sha("HEAD"))

        # A timed-out prefetch chunk logs a warning and continues to later chunks (does not abort remaining chunks)
        two_chunk_paths = [f"Tengoku/Seed/Mod{i}.lean" for i in range(ir.PREFETCH_CHUNK + 5)]
        ls_two = "\0".join(f"100644 blob {i:040x}\t{p}" for i, p in enumerate(two_chunk_paths)) + "\0"
        fetch_seen = 0

        def fake_timeout(cmd, **kw):
            nonlocal fetch_seen
            if cmd[:3] == ["git", "config", "--get"]:
                return subprocess.CompletedProcess(cmd, 0, stdout="true\n", stderr="")
            if cmd[:2] == ["git", "cat-file"]:
                return subprocess.CompletedProcess(cmd, 0, stdout=f"tree {'b' * 40}\n", stderr="")
            if cmd[:3] == ["git", "ls-tree", "-r"]:
                return subprocess.CompletedProcess(cmd, 0, stdout=ls_two, stderr="")
            fetch_seen += 1
            if fetch_seen == 1:
                raise subprocess.TimeoutExpired(cmd, 180)
            return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

        with mock.patch.object(ir.subprocess, "run", side_effect=fake_timeout):
            ir._prefetch_blobs("HEAD", two_chunk_paths)
        self.assertEqual(fetch_seen, 2)

        # Regression guard: queue-gate.yml MUST only set evo_sync=1 on refs/heads/evolution when is_evolution_sync holds,
        # and the delta step MUST gate its build skip strictly on steps.seed.outputs.evo_sync == '1'.
        qg = (TREE / ".github" / "workflows" / "queue-gate.yml").read_text(encoding="utf-8")
        self.assertEqual(qg.count("evo_sync=1"), 1)
        self.assertIn(
            'elif [ "$TENGOKU_BRANCH_REF" = "refs/heads/evolution" ] && python3 -c \'import sys; sys.path.insert(0, "scripts/ci"); import evolution_check as ec; sys.exit(0 if ec.is_evolution_sync(sys.argv[1], sys.argv[2]) else 1)\' "${{ github.event.merge_group.base_sha }}" HEAD; then\n              evo_sync=1',
            qg,
        )
        self.assertIn('EVO_SYNC: "${{ steps.seed.outputs.evo_sync }}"', qg)
        self.assertIn('if [ "$EVO_SYNC" = 1 ]; then', qg)
        self.assertIn('seed_args=("origin/$evo_branch")', qg)
        self.assertIn('restore_extra=(--want "origin/$evo_branch")', qg)

    def test_four_stage_rehearsal_and_hardening_guards(self) -> None:
        # 1. Run full 4-stage evolution_rehearsal harness end-to-end (real partial clones + >100 seed modules + CLI entrypoint)
        import contextlib
        import io

        import evolution_rehearsal as er

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            cli_rc = er.main([])
        self.assertEqual(cli_rc, 0, buf.getvalue())
        self.assertIn("0 failed", buf.getvalue())

        # Cover detect-secrets helper paths (missing hook require=False/True, and mocked hook pass/fail)
        with mock.patch.object(er.shutil, "which", return_value=None):
            ok_opt, _ = er._check_detect_secrets("a.txt", "ok", [], require=False)
            ok_req, _ = er._check_detect_secrets("a.txt", "ok", [], require=True)
            self.assertTrue(ok_opt)
            self.assertFalse(ok_req)
        with (
            mock.patch.object(er.shutil, "which", return_value="/usr/bin/detect-secrets-hook"),
            mock.patch.object(
                er,
                "_run",
                side_effect=lambda cmd, **kw: (
                    subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")
                    if cmd[0] == "git"
                    else subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")
                ),
            ),
        ):
            ok_pass, _ = er._check_detect_secrets("a.txt", "ok", ["--pat"], require=True)
            self.assertTrue(ok_pass)
        with (
            mock.patch.object(er.shutil, "which", return_value="/usr/bin/detect-secrets-hook"),
            mock.patch.object(
                er,
                "_run",
                side_effect=lambda cmd, **kw: (
                    subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")
                    if cmd[0] == "git"
                    else subprocess.CompletedProcess(cmd, 1, stdout="secret found", stderr="")
                ),
            ),
        ):
            ok_fail, msg_fail = er._check_detect_secrets("a.txt", "secret", [], require=True)
            self.assertFalse(ok_fail)
            self.assertIn("secret found", msg_fail)

        # Cover real_seed_repo + --lean path in rehearsal harness against a lightweight repo with mocked lake/lean tools
        r_rs = EvoRepo({"alpha": ("1" * 40, ["Alpha.t1"])})
        self.addCleanup(r_rs.cleanup)
        r_rs.write("lean-toolchain", "leanprover/lean4:v4.38.0-rc2\n")
        r_rs.write("Tengoku/Seed/Init.lean", "theorem seed_init : True := trivial\n")
        r_rs.git("rm", "-rfq", "Tengoku/Alpha", "Tengoku/Alpha.lean", "data/intake/alpha")
        r_rs.write("Tengoku/All.lean", "import Tengoku\n")
        r_rs.write("data/evolution/v4.38.0-rc2/seed.json", '{"schema": 1}\n')
        r_rs.commit("synthetic real-seed commit")
        real_orig_run = er._run

        def fake_lean_run(cmd, **kw):
            if cmd and cmd[0] == "lake":
                if "tengoku-axioms" in cmd:
                    return subprocess.CompletedProcess(cmd, 0, stdout="axioms: 1 ok\n", stderr="")
                if "tengoku-leakscan" in cmd:
                    return subprocess.CompletedProcess(cmd, 0, stdout="summary: 0 leaks, 0 roots\n", stderr="")
                return subprocess.CompletedProcess(cmd, 0, stdout="built\n", stderr="")
            if cmd and len(cmd) >= 2 and str(cmd[1]).endswith("roots_gate.py"):
                return subprocess.CompletedProcess(cmd, 0, stdout="roots ok\n", stderr="")
            return real_orig_run(cmd, **kw)

        with mock.patch.object(er, "_run", side_effect=fake_lean_run):
            rs_results = er.run_rehearsal(require_detect_secrets=False, real_seed_repo=r_rs.dir, run_lean=True)
        rs_failed = [f"{x.stage}:{x.name} -> {x.detail}" for x in rs_results if not x.ok]
        self.assertEqual(rs_failed, [], "\n".join(rs_failed))
        self.assertTrue(any(x.stage == "real-seed-lean" for x in rs_results))

        # 2. Fail-closed negative checks for lint_banked on evolution-seed and evolution-promote
        r = EvoRepo({"alpha": ("1" * 40, ["Alpha.t1"])})
        self.addCleanup(r.cleanup)
        base_sha = r.base_sha
        r.git("checkout", "-q", "-b", "bad-seed")
        r.write("Tengoku/Seed/Init.lean", "unsafe def seed_ok : Nat := 0\n")
        # Smuggling a forbidden path (scripts/x.py) disqualifies evolution-seed exemption in lint_banked!
        r.write("scripts/smuggled.py", "print(1)\n")
        r.write("data/evolution/v4.38.0-rc2/seed.json", '{"schema": 1}\n')
        bad_seed_sha = r.commit("bad seed touching scripts")
        rc_bs, out_bs = r.gate("lint_banked.py", base_sha, bad_seed_sha, env={"PR_BASE_REF": "evolution"})
        self.assertNotEqual(rc_bs, 0, out_bs)
        self.assertIn("unsafe/partial definitions", out_bs)

        # Valid evolution-seed touching Tengoku/EquationalTheories with forbidden `#eval` MUST STILL FAIL lint_banked!
        r.git("checkout", "-q", "-B", "bad-eq-seed", base_sha)
        r.write("Tengoku/Seed/Init.lean", "unsafe def seed_ok : Nat := 0\n")
        r.write("Tengoku/EquationalTheories/Basic.lean", "theorem eq_ok : True := trivial\n#eval 1\n")
        r.write("data/evolution/v4.38.0-rc2/seed.json", '{"schema": 1}\n')
        bad_eq_sha = r.commit("bad eq compat edit")
        rc_eq, out_eq = r.gate("lint_banked.py", base_sha, bad_eq_sha, env={"PR_BASE_REF": "evolution"})
        self.assertNotEqual(rc_eq, 0, out_eq)
        self.assertIn("#eval", out_eq)

        # 3. Fail-closed negative checks for credits.py --evolution-promote:
        #    (a) manifest strips source_url
        r.git("checkout", "-q", "-B", "bad-prom-credits", base_sha)
        r.write(
            "data/intake/alpha/manifest.jsonl",
            json.dumps({"name": "Alpha.t1", "statement": "theorem Alpha.t1 : True", "toolchain": "leanprover/lean4:v4.38.0-rc2"}) + "\n",
        )
        bad_cred_sha = r.commit("strip source_url from alpha manifest")
        rc_cr, out_cr = r.gate("credits.py", base_sha, bad_cred_sha, "--evolution-promote")
        self.assertNotEqual(rc_cr, 0, out_cr)

        #    (b) single head line MUST NOT cover both an exact credit line AND a terminator-split credit line
        r.git("checkout", "-q", "-B", "two-credit-base", base_sha)
        r.write("Tengoku/Alpha/TermSplit.lean", "/-- Credit: A -/\n-- Credit: A\ntheorem ts : True := trivial\n")
        ts_base = r.commit("add two credit lines")
        r.write("Tengoku/Alpha/TermSplit.lean", "-- Credit: A\ntheorem ts : True := trivial\n")
        ts_head = r.commit("drop one credit line keeping only one matching line")
        rc_ts, out_ts = r.gate("credits.py", ts_base, ts_head, "--evolution-promote")
        self.assertNotEqual(rc_ts, 0, out_ts)
        self.assertIn("Tengoku/Alpha/TermSplit.lean", out_ts)

        #    (c) single docstring terminator split (when only 1 line existed and `-/` moved to next line) MUST PASS
        r.git("checkout", "-q", "-B", "one-credit-base", base_sha)
        r.write("Tengoku/Alpha/TermSplitOk.lean", "/-- Credit: B -/\ntheorem ts_ok : True := trivial\n")
        ts_ok_base = r.commit("add single docstring credit")
        r.write("Tengoku/Alpha/TermSplitOk.lean", "/-- Credit: B\n@isnad1 x -/\ntheorem ts_ok : True := trivial\n")
        ts_ok_head = r.commit("move docstring terminator for isnad tag")
        rc_ts_ok, out_ts_ok = r.gate("credits.py", ts_ok_base, ts_ok_head, "--evolution-promote")
        self.assertEqual(rc_ts_ok, 0, out_ts_ok)

        #    (d) missing base or head blob in batched evo credit check MUST FAIL CLOSED (never silently pass)
        import runpy

        import _git as _g_cred

        old_g_root = _g_cred.ROOT
        try:
            _g_cred.ROOT = r.dir
            for missing_side, fake_blobs in (
                ("base", lambda rev, paths, **_kw: {} if rev == ts_ok_base else {p: b"x" for p in paths}),
                ("head", lambda rev, paths, **_kw: {p: b"-- Credit: B\n" for p in paths} if rev == ts_ok_base else {}),
            ):
                with (
                    mock.patch.object(_g_cred, "read_blobs_bytes", side_effect=fake_blobs),
                    mock.patch.object(sys, "argv", ["credits.py", ts_ok_base, ts_ok_head, "--evolution-promote"]),
                ):
                    err_buf = io.StringIO()
                    with contextlib.redirect_stdout(err_buf), self.assertRaises(SystemExit) as cm_ex:
                        runpy.run_path(str(CI / "credits.py"), run_name="__main__")
                    self.assertEqual(cm_ex.exception.code, 1)
                    self.assertIn(f"could not read {missing_side} blob", err_buf.getvalue())
        finally:
            _g_cred.ROOT = old_g_root

        # 4. Fail-closed negative check for lint_banked on evolution-promote when upgraded intake module contains #eval
        r.git("checkout", "-q", "-B", "bad-prom-lint", base_sha)
        r.write("Tengoku/Seed/Init.lean", "unsafe def seed_ok : Nat := 0\n")
        r.write("Tengoku/Alpha/Mod.lean", "import Tengoku\n#eval 42\ntheorem alpha_t : True := trivial\n")
        r.write("data/evolution/v4.38.0-rc2/graduation.json", '{"schema": 1}\n')
        bad_pl_sha = r.commit("bad promote with eval in intake module")
        rc_pl, out_pl = r.gate("lint_banked.py", base_sha, bad_pl_sha, env={"PR_BASE_REF": "main", "TENGOKU_INTAKE_LINT": "proposed"})
        self.assertNotEqual(rc_pl, 0, out_pl)
        self.assertIn("#eval", out_pl)

        # 5. Shared _git.read_blobs_bytes + added_lines_for + removed_lines_for direct verification
        import _git

        old_root = _git.ROOT
        try:
            _git.ROOT = r.dir
            blobs = _git.read_blobs_bytes(bad_pl_sha, ["Tengoku/Alpha/Mod.lean", "Tengoku/DoesNotExist.lean"])
            self.assertIn("Tengoku/Alpha/Mod.lean", blobs)
            self.assertNotIn("Tengoku/DoesNotExist.lean", blobs)
            added = _git.added_lines_for(base_sha, bad_pl_sha, "Tengoku/Alpha/Mod.lean")
            self.assertTrue(any("#eval 42" in line for _, line in added))
            removed = _git.removed_lines_for(base_sha, bad_cred_sha, "data/intake/alpha/manifest.jsonl")
            self.assertTrue(any("source_url" in line for _, line in removed))
        finally:
            _git.ROOT = old_root

        # 6. Parallel multi-library SLSA verification preserves sorted deterministic error ordering & thread-safe cache
        r2 = EvoRepo({"alpha": ("1" * 40, ["Alpha.t1"])})
        self.addCleanup(r2.cleanup)
        r2.write("Tengoku/Beta.lean", "import Tengoku.Beta.Mod\n")
        r2.write("Tengoku/Beta/Mod.lean", "import Tengoku\ntheorem beta_t : True := trivial\n")
        r2.write(
            "data/intake/beta/manifest.jsonl",
            json.dumps(
                {
                    "name": "Beta.t1",
                    "statement": "theorem Beta.t1 : True",
                    "module": "Tengoku.Beta.Mod",
                    "via": "equal",
                    "toolchain": "leanprover/lean4:v4.38.0-rc2",
                    "source_url": "https://github.com/org/beta/blob/" + "2" * 40 + "/Mod.lean#L1",
                }
            )
            + "\n",
        )
        r2.write("data/intake/beta/report.json", json.dumps({"gate2_unjudged": [], "bundle_sha256": "c" * 64}) + "\n")
        base2 = r2.commit("add beta")
        r2.write("Tengoku/Alpha/Mod.lean", "import Tengoku\ntheorem alpha_t : True := by trivial\n")
        r2.write("Tengoku/Beta/Mod.lean", "import Tengoku\ntheorem beta_t : True := by trivial\n")
        head2 = r2.commit("touch alpha and beta")
        old_ec_root = ec.ROOT
        old_git_root = _git.ROOT
        try:
            ec.ROOT = r2.dir
            _git.ROOT = r2.dir
            hm2 = ec._read_intake_manifests(head2)
            with (
                mock.patch.dict(os.environ, {"GITHUB_REPOSITORY": "competemath/tengoku"}),
                mock.patch.object(ec, "_verify_tar_attestation", return_value=False),
            ):
                slsa_errs = ec._verify_intake_slsa_provenance(
                    base2,
                    head2,
                    ec.changed_files(base2, head2),
                    hm2,
                    expected_factory_sha="a" * 40,
                )
            self.assertEqual(len(slsa_errs), 2)
            self.assertTrue(slsa_errs[0].startswith("alpha:"))
            self.assertTrue(slsa_errs[1].startswith("beta:"))
        finally:
            ec.ROOT = old_ec_root
            _git.ROOT = old_git_root

    def test_check_preservation_entails_and_injective_base_records(self) -> None:
        base_m = {
            "alpha-lib": ec.LibraryManifest(
                {
                    "A.t_entails": "theorem A.t_entails : True",
                    "A.t_renamed": "theorem A.t_renamed : fourier 0 = 1",
                    "A.t_root": "theorem root_thm : True",
                    "A.t_zdup": "theorem A.t_zdup : True",
                },
                {
                    "A.t_entails": "equal",
                    "A.t_renamed": "equal",
                    "A.t_root": "equal",
                    "A.t_zdup": "equal",
                },
                {
                    "A.t_entails": "Tengoku.AlphaLib.Mod",
                    "A.t_renamed": "Tengoku.AlphaLib.Mod",
                    "A.t_root": "Tengoku.AlphaLib.Mod",
                    "A.t_zdup": "Tengoku.AlphaLib.Mod",
                },
                {"leanprover/lean4:v4.34.0-rc2"},
                {"1" * 40},
            )
        }
        head_m = {
            "alpha-lib": ec.LibraryManifest(
                {
                    "A.t_entails": "theorem A.t_entails : True",
                    "A.t_renamed": "theorem A.t_renamed : AddCircle.fourier 0 = 1",
                    "Tengoku.AlphaLib.root_thm": "theorem Tengoku.AlphaLib.root_thm : True",
                },
                {
                    "A.t_entails": "entails",
                    "A.t_renamed": "entails",
                    "Tengoku.AlphaLib.root_thm": "equal",
                },
                {
                    "A.t_entails": "Tengoku.AlphaLib.Mod",
                    "A.t_renamed": "Tengoku.AlphaLib.Mod",
                    "Tengoku.AlphaLib.root_thm": "Tengoku.AlphaLib.Mod",
                },
                {"leanprover/lean4:v4.38.0-rc2"},
                {"1" * 40},
                {
                    "A.t_renamed": ("A.t_renamed", "theorem A.t_renamed : fourier 0 = 1", "entails"),
                    "A.t_root": ("Tengoku.AlphaLib.root_thm", "theorem root_thm : True", "equal"),
                    # Attempting to reuse an already-consumed head theorem for a second base theorem MUST be rejected!
                    "A.t_zdup": ("Tengoku.AlphaLib.root_thm", "theorem A.t_zdup : True", "equal"),
                },
            )
        }
        elig, pres, miss, errs = ec.check_preservation(base_m, head_m, {}, {}, None)
        self.assertEqual(errs, [])
        self.assertEqual(elig, 4)
        self.assertEqual(pres, 3)
        self.assertEqual(miss, {"alpha-lib": ["A.t_zdup"]})

        # Ghost mapped_head_name absent from head_m.statements MUST NOT count as preserved
        ghost_head = {
            "alpha-lib": ec.LibraryManifest(
                {},
                {},
                {},
                {"leanprover/lean4:v4.38.0-rc2"},
                {"1" * 40},
                {"A.t_entails": ("Ghost.missing", "theorem A.t_entails : True", "equal")},
            )
        }
        elig_g, pres_g, miss_g, _ = ec.check_preservation(base_m, ghost_head, {}, {}, None)
        self.assertEqual((elig_g, pres_g), (4, 0))
        self.assertEqual(len(miss_g["alpha-lib"]), 4)

    def test_pr_gate_evolution_overlay_and_multi_tar_provenance_steps(self) -> None:
        wf_text = (Path(__file__).resolve().parents[3] / ".github" / "workflows" / "pr-gate.yml").read_text(encoding="utf-8")
        try:
            import yaml
        except ModuleNotFoundError:
            self.skipTest("PyYAML not installed")
        doc = yaml.safe_load(wf_text)
        intake_steps = doc["jobs"]["intake"]["steps"]
        overlay_run = next(s["run"] for s in intake_steps if s.get("name") == "Main's current gate scripts on an evolution branch")
        prov_run = next(s["run"] for s in intake_steps if str(s.get("name", "")).startswith("provenance"))

        # 1. Exercise the evolution gate-script overlay step against a real bare git remote
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bare = root / "origin.git"
            subprocess.run(["git", "init", "-q", "--bare", str(bare)], check=True)
            work = root / "work"
            subprocess.run(["git", "init", "-q", "-b", "main", str(work)], check=True)
            subprocess.run(["git", "-C", str(work), "config", "user.email", "t@example.com"], check=True)
            subprocess.run(["git", "-C", str(work), "config", "user.name", "T"], check=True)
            subprocess.run(["git", "-C", str(work), "remote", "add", "origin", bare.as_uri()], check=True)
            (work / "scripts" / "ci").mkdir(parents=True)
            (work / "schemas").mkdir()
            (work / "lean-toolchain").write_text("leanprover/lean4:v4.38.0-rc2\n", encoding="utf-8")
            (work / "scripts" / "ci" / "intake_check.py").write_text("# old evolution script\n", encoding="utf-8")
            (work / "schemas" / "allowed-options.json").write_text('{"allowed": []}\n', encoding="utf-8")
            subprocess.run(["git", "-C", str(work), "add", "-A"], check=True)
            subprocess.run(["git", "-C", str(work), "commit", "-q", "-m", "evo"], check=True)
            subprocess.run(["git", "-C", str(work), "push", "-q", "origin", "HEAD:refs/heads/evolution"], check=True)

            (work / "lean-toolchain").write_text("leanprover/lean4:v4.34.0-rc2\n", encoding="utf-8")
            (work / "scripts" / "ci" / "intake_check.py").write_text("# updated main script\n", encoding="utf-8")
            (work / "schemas" / "allowed-options.json").write_text('{"allowed": ["maxHeartbeats"]}\n', encoding="utf-8")
            subprocess.run(["git", "-C", str(work), "add", "-A"], check=True)
            subprocess.run(["git", "-C", str(work), "commit", "-q", "-m", "main"], check=True)
            subprocess.run(["git", "-C", str(work), "push", "-q", "origin", "HEAD:refs/heads/main"], check=True)

            subprocess.run(["git", "-C", str(work), "checkout", "-q", "origin/evolution"], check=True)
            r_main = subprocess.run(
                ["bash", "-e", "-o", "pipefail", "-c", overlay_run],
                cwd=work,
                env={**os.environ, "BASE_BRANCH": "main"},
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(r_main.returncode, 0, r_main.stderr)
            self.assertIn("old evolution", (work / "scripts" / "ci" / "intake_check.py").read_text(encoding="utf-8"))

            r_evo = subprocess.run(
                ["bash", "-e", "-o", "pipefail", "-c", overlay_run],
                cwd=work,
                env={**os.environ, "BASE_BRANCH": "evolution"},
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(r_evo.returncode, 0, r_evo.stderr)
            self.assertIn("updated main", (work / "scripts" / "ci" / "intake_check.py").read_text(encoding="utf-8"))
            self.assertIn("maxHeartbeats", (work / "schemas" / "allowed-options.json").read_text(encoding="utf-8"))
            self.assertEqual((work / "lean-toolchain").read_text(encoding="utf-8").strip(), "leanprover/lean4:v4.38.0-rc2")

        # 2. Exercise the multi-tar provenance bash step with a fake `gh` binary
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            shim = root / "shim"
            bundles = root / "bundles"
            calls = root / "calls.log"
            shim.mkdir()
            bundles.mkdir()
            (shim / "gh").write_text(
                '#!/usr/bin/env bash\nprintf "%s\\n" "$*" >> "$GH_CALLS"\n'
                'case "$*" in *bad.tar*) exit 1 ;; *bump-sharded.yml*--source-ref\\ refs/heads/main*--deny-self-hosted-runners*) exit 0 ;; *) exit 1 ;; esac\n',
                encoding="utf-8",
            )
            (shim / "gh").chmod(0o755)
            env = {
                **os.environ,
                "PATH": f"{shim}{os.pathsep}{os.environ['PATH']}",
                "RUNNER_TEMP": str(root),
                "GH_CALLS": str(calls),
            }
            # 0 tars MUST fail closed
            r_empty = subprocess.run(["bash", "-e", "-o", "pipefail", "-c", prov_run], env=env, capture_output=True, text=True, check=False)
            self.assertNotEqual(r_empty.returncode, 0)

            # 2 valid tars pass when bump-sharded.yml matches
            for name in ("000-alpha.tar", "001-beta.tar"):
                (bundles / name).write_bytes(b"tar")
            r_ok = subprocess.run(["bash", "-e", "-o", "pipefail", "-c", prov_run], env=env, capture_output=True, text=True, check=False)
            self.assertEqual(r_ok.returncode, 0, r_ok.stderr)
            logged = calls.read_text(encoding="utf-8")
            self.assertIn("000-alpha.tar", logged)
            self.assertIn("001-beta.tar", logged)

            # Any single unverified tar in the wave MUST fail the entire provenance step
            (bundles / "002-bad.tar").write_bytes(b"bad")
            r_bad = subprocess.run(["bash", "-e", "-o", "pipefail", "-c", prov_run], env=env, capture_output=True, text=True, check=False)
            self.assertNotEqual(r_bad.returncode, 0)

    def test_multi_library_evolution_wave_intake_and_main_rejection(self) -> None:
        import test_extend as tex

        r = tex.Extend().repo(with_library=False)
        tc = (r.dir / "lean-toolchain").read_text(encoding="utf-8").strip()
        isnad_tag = "/--\n@isnad1 id=lt.1h1v.s4.e631271cce5e from=translated src=- shape=35bd48ee vocab=4aa3b9a0\n-/\n"
        for lib, ns, thm in (("alpha-lib", "AlphaLib", "Alpha.one"), ("beta-lib", "BetaLib", "Beta.two")):
            r.write(
                f"Tengoku/{ns}/Basic.lean",
                f"import Tengoku\nnamespace {thm.split('.')[0]}\n{isnad_tag}theorem {thm.split('.')[1]} : 1 + 1 = 2 := rfl\nend {thm.split('.')[0]}\n",
            )
            r.write(f"Tengoku/{ns}.lean", f"import Tengoku.{ns}.Basic\n")
            r.write(
                f"data/intake/{lib}/manifest.jsonl",
                json.dumps(
                    {
                        "name": thm,
                        "statement": f"theorem {thm} : 1 + 1 = 2",
                        "module": f"Tengoku.{ns}.Basic",
                        "library": lib,
                        "toolchain": tc,
                        "source_url": f"https://github.com/example/{lib}/blob/{'1' * 40}/Basic.lean#L1",
                        "via": "entails",
                    }
                )
                + "\n",
            )
            r.write(f"data/intake/{lib}/report.json", json.dumps({"library": lib, "gate2_unjudged": []}) + "\n")
        base_all = (r.dir / "Tengoku/All.lean").read_text(encoding="utf-8").rstrip("\n")
        r.write("Tengoku/All.lean", f"{base_all}\nimport Tengoku.AlphaLib\nimport Tengoku.BetaLib\n")
        r.commit("evolution wave of two libraries")

        # 1. Targeting main MUST strictly reject multi-library intake PRs in both classify.py and intake_check.py
        rc_cls_main, out_cls_main = r.gate(
            "classify.py",
            env={"PR_BASE_REF": "main", "PR_ACTOR": "tengoku-intake[bot]", "TENGOKU_BOT": "tengoku-bot"},
        )
        self.assertNotEqual(rc_cls_main, 0)
        self.assertIn("one library's bundle", out_cls_main)
        rc_in_main, out_in_main = r.gate("intake_check.py", env={"PR_BASE_REF": "main"})
        self.assertNotEqual(rc_in_main, 0)
        self.assertIn("exactly one", out_in_main)

        # 2. Unauthorized actor targeting evolution MUST still be rejected
        rc_bad_actor, out_bad_actor = r.gate(
            "classify.py",
            env={"PR_BASE_REF": "evolution", "PR_ACTOR": "mallory", "TENGOKU_BOT": "tengoku-bot"},
        )
        self.assertNotEqual(rc_bad_actor, 0)
        self.assertIn("factory's account", out_bad_actor)

        # 3. Authorized intake App targeting evolution passes classify.py, intake_check.py --tar-dir, born_tagged.py, and autotag.py
        rc_cls_evo, out_cls_evo = r.gate(
            "classify.py",
            env={"PR_BASE_REF": "evolution", "PR_ACTOR": "tengoku-intake[bot]", "TENGOKU_BOT": "tengoku-bot"},
        )
        self.assertEqual(rc_cls_evo, 0, out_cls_evo)
        self.assertIn("class=intake", out_cls_evo)

        with tempfile.TemporaryDirectory() as td:
            rc_in_evo, out_in_evo = r.gate(
                "intake_check.py",
                "main",
                "pr",
                "--lint",
                "proposed",
                "--tar-dir",
                td,
                env={"PR_BASE_REF": "evolution", "TENGOKU_ISNAD_REQUIRED": "1"},
            )
            self.assertEqual(rc_in_evo, 0, out_in_evo)
            tars = sorted(p.name for p in Path(td).glob("*.tar"))
            self.assertEqual(tars, ["000-alpha-lib.tar", "001-beta-lib.tar"])

        rc_bt, out_bt = r.gate("born_tagged.py", env={"PR_BASE_REF": "evolution", "TENGOKU_ISNAD_REQUIRED": "1"})
        self.assertEqual(rc_bt, 0, out_bt)

        base_sha = r.git("rev-parse", "main").strip()
        head_sha = r.git("rev-parse", "pr").strip()
        rc_at, out_at = r.gate(
            "autotag.py",
            "plan",
            base_sha,
            head_sha,
            "tengoku-intake[bot]",
            env={"PR_BASE_REF": "evolution", "TENGOKU_ISNAD_REQUIRED": "1", "LINT": "proposed"},
        )
        self.assertEqual(rc_at, 0, out_at)
        plan_doc = json.loads(out_at.strip().splitlines()[-1])
        self.assertTrue(plan_doc["tagged"])
        self.assertEqual(plan_doc["refused"], "")

        # 4. Wave flag & path-confinement rejections (`--lint`, `--tar`, `--tar-dir` traversal)
        rc_bad_lint, out_bad_lint = r.gate("intake_check.py", "main", "pr", "--lint", "bogus", env={"PR_BASE_REF": "evolution"})
        self.assertNotEqual(rc_bad_lint, 0)
        self.assertIn("--lint is one of", out_bad_lint)

        rc_bad_tar, out_bad_tar = r.gate("intake_check.py", "main", "pr", "--tar", "x.tar", env={"PR_BASE_REF": "evolution"})
        self.assertNotEqual(rc_bad_tar, 0)
        self.assertIn("--tar-dir", out_bad_tar)

        for bad_dir in ("../outside", "/etc/tengoku-evil", "-flag"):
            rc_td, out_td = r.gate("intake_check.py", "main", "pr", "--tar-dir", bad_dir, env={"PR_BASE_REF": "evolution"})
            self.assertNotEqual(rc_td, 0)
            self.assertIn("--tar-dir", out_td)

    def test_evolution_wave_error_branches_and_single_lib_tar_dir(self) -> None:
        import test_extend as tex

        # Single-library `--tar-dir` builds `000-<lib>.tar` and enforces path confinement
        r1 = tex.Extend().repo(with_library=False)
        tc = (r1.dir / "lean-toolchain").read_text(encoding="utf-8").strip()
        r1.write("Tengoku/SoloLib/Basic.lean", "import Tengoku\nnamespace Solo\ntheorem t1 : 1 = 1 := rfl\nend Solo\n")
        r1.write("Tengoku/SoloLib.lean", "import Tengoku.SoloLib.Basic\n")
        r1.write(
            "data/intake/solo-lib/manifest.jsonl",
            json.dumps(
                {
                    "name": "Solo.t1",
                    "statement": "theorem Solo.t1 : 1 = 1",
                    "module": "Tengoku.SoloLib.Basic",
                    "library": "solo-lib",
                    "toolchain": tc,
                    "via": "equal",
                }
            )
            + "\n",
        )
        r1.write("data/intake/solo-lib/report.json", json.dumps({"library": "solo-lib", "gate2_unjudged": []}) + "\n")
        base_all = (r1.dir / "Tengoku/All.lean").read_text(encoding="utf-8").rstrip("\n")
        r1.write("Tengoku/All.lean", f"{base_all}\nimport Tengoku.SoloLib\n")
        r1.commit("single-lib intake")
        with tempfile.TemporaryDirectory() as td:
            rc_s, out_s = r1.gate("intake_check.py", "main", "pr", "--tar-dir", td, env={"TENGOKU_ISNAD_REQUIRED": "1"})
            self.assertEqual(rc_s, 0, out_s)
            self.assertEqual([p.name for p in Path(td).glob("*.tar")], ["000-solo-lib.tar"])

        # Broken multi-library wave exercising all shape, manifest, report, duplicate, import, and allowlist error branches
        r2 = tex.Extend().repo(with_library=True)
        tc2 = (r2.dir / "lean-toolchain").read_text(encoding="utf-8").strip()
        # Library 1: `foo` ALREADY exists at base (`with_library=True`) + bad report + bad manifest rows + bad Lean import & `#eval`
        r2.write("Tengoku/AlphaLib/Basic.lean", "import Mathlib\n#eval 1\ntheorem bad : True := trivial\n")
        r2.write("Tengoku/AlphaLib.lean", "import Tengoku.AlphaLib.Basic\n")
        r2.write(
            "data/intake/alpha-lib/manifest.jsonl",
            "\n".join(
                [
                    '"not-an-object"',
                    json.dumps(
                        {
                            "name": "Shared.dup",
                            "statement": "",
                            "module": "Tengoku.AlphaLib.Missing",
                            "library": "wrong-lib",
                            "toolchain": "leanprover/lean4:v4.0.0",
                        }
                    ),
                    json.dumps(
                        {
                            "name": "Shared.dup",
                            "statement": "theorem Shared.dup : True",
                            "module": "Tengoku.AlphaLib.Basic",
                            "library": "alpha-lib",
                            "toolchain": tc2,
                        }
                    ),
                ]
            )
            + "\n",
        )
        r2.write("data/intake/alpha-lib/report.json", "not-json")
        r2.write("data/intake/alpha-lib/parts/002.json", "{}\n")
        r2.write("README-UNEXPECTED.md", "rogue\n")

        # Library 2: cross-library duplicate theorem `Shared.dup` + `gate2_unjudged != []`
        r2.write("Tengoku/BetaLib/Basic.lean", "import Tengoku\ntheorem b : True := trivial\n")
        r2.write("Tengoku/BetaLib.lean", "import Tengoku.BetaLib.Basic\n")
        r2.write(
            "data/intake/beta-lib/manifest.jsonl",
            json.dumps(
                {
                    "name": "Shared.dup",
                    "statement": "theorem Shared.dup : True",
                    "module": "Tengoku.BetaLib.Basic",
                    "library": "beta-lib",
                    "toolchain": tc2,
                }
            )
            + "\n",
        )
        r2.write("data/intake/beta-lib/report.json", json.dumps({"library": "beta-lib", "gate2_unjudged": ["Basic"]}) + "\n")
        # Omit BetaLib from All.lean to trigger All.lean mismatch too
        r2.write("Tengoku/All.lean", "import Tengoku.AlphaLib\n")
        r2.commit("broken wave")

        rc_bw, out_bw = r2.gate("intake_check.py", "main", "pr", "--lint", "proposed", env={"PR_BASE_REF": "evolution"})
        self.assertNotEqual(rc_bw, 0)
        for expected in (
            "no parts/NNN.json",
            "README-UNEXPECTED.md",
            "All.lean must gain",
            "not a JSON report",
            "gate2_unjudged",
            "not a JSON object",
            "Shared.dup twice",
            "; and 4 more",
        ):
            self.assertIn(expected, out_bw)


if __name__ == "__main__":
    unittest.main()
