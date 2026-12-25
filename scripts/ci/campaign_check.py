#!/usr/bin/env python3
"""campaign_check.py: a CI-class change comes with an attested sandbox campaign, or with a waiver only the approver account can give.

Run by .github/workflows/campaign-gate.yml (pull_request_target: the base branch's copy of this script, so a pull request cannot weaken its own gate; nothing of the PR is checked out or run).
Environment: PR (number), REPO, SHA (the PR's head commit), GH_TOKEN. The approver and sandbox repository are constants below.

  1. The PR's changed files are read from the API. scripts/ci/ci_paths.py says which are CI-class: none -> this check passes at once.
  2. A CI-class change needs ONE of:
     - an ATTESTED SANDBOX CAMPAIGN for SHA in competemath/tengoku-sandbox (.github/workflows/campaign.yml@refs/heads/main), whose result-<SHA> artifact passes
       `gh attestation verify` (Sigstore SLSA v1 build provenance from the sandbox's main branch), matches main's `scripts/ci/sandbox_campaign/expected.json` digest,
       and reports `ok: true` (JSON boolean) for REPO and SHA;
     - a WAIVER: a review of the PR (approved or commented, not dismissed or requesting changes), on this very commit, by APPROVER, with a line
       `campaign-waiver: <reason of at least 20 characters>`. A push after the waiver voids it (the review is on the old commit), like any approval.
Exit 0: not CI-class, attested campaign passed, or waived. Exit 1: CI-class and neither.
"""

from __future__ import annotations

import base64
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Callable

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ci_paths

# Constants on purpose: repository variables could be edited without a pull request. Changing these is a CI-class change like any other.
APPROVER = "mikaelbashir14096545"
SANDBOX_REPO = "competemath/tengoku-sandbox"
SANDBOX_WORKFLOW = "campaign.yml"
SANDBOX_EXPECTED_PATH = "scripts/ci/sandbox_campaign/expected.json"

ACCEPTED_STATES = {"APPROVED", "COMMENTED"}  # not CHANGES_REQUESTED, and a DISMISSED review keeps its body in the API but no longer counts
MIN_REASON = 20
WAIT_START_LIMIT_S = 1800  # sandbox polls every 15 minutes; if nothing started after 30 minutes, do not wait full timeout
WAIT_FINISH_LIMIT_S = 3000
POLL_INTERVAL_S = 30

SHA_RE = re.compile(r"^[0-9a-f]{40}$")
REPO_RE = re.compile(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$")
# no lazy quantifier in front of a trailing-space class (it backtracks, super-linear on a crafted body): the reason is taken whole and stripped
WAIVER = re.compile(r"^[ \t]*campaign-waiver:[ \t]*(?P<reason>\S.*)$", re.MULTILINE | re.IGNORECASE)


def waiver(reviews: list[dict], approver: str, sha: str) -> tuple[str | None, list[str]]:
    """(reason, problems): the newest acceptable waiver, and what was wrong with the others (so a refusal can say why)"""
    problems: list[str] = []
    for r in sorted(reviews, key=lambda r: r.get("submitted_at") or "", reverse=True):
        m = WAIVER.search(r.get("body") or "")
        if not m or r.get("state") not in ACCEPTED_STATES:
            continue
        who = ((r.get("user") or {}).get("login") or "").lower()
        if who != approver.lower():
            problems.append(f"a waiver by {who or 'nobody'}, not by {approver}")
        elif r.get("commit_id") != sha:
            problems.append(f"a waiver on commit {(r.get('commit_id') or '?')[:8]}, not on the head {sha[:8]} (a push voids it)")
        elif len(m.group("reason").strip()) < MIN_REASON:
            problems.append(f"a waiver whose reason is under {MIN_REASON} characters")
        else:
            return m.group("reason").strip(), problems
    return None, problems


def _first_err_line(stderr: str | None, stdout: str | None, fallback: str, max_len: int = 180) -> str:
    text = (stderr or "").strip() or (stdout or "").strip()
    lines = text.splitlines()
    return (lines[0] if lines else fallback)[:max_len]


def verify_campaign_result(
    result_doc: Any,
    repo: str,
    sha: str,
    expected_sha256: str,
    run_id: int | None = None,
) -> tuple[bool, str]:
    """Validate the attested `result.json` payload produced by `competemath/tengoku-sandbox`'s `judge` job."""
    if not isinstance(result_doc, dict):
        return False, "campaign result.json is not a JSON object"
    problems: list[str] = []
    if result_doc.get("schema") != 1:
        problems.append(f"unsupported campaign result schema {result_doc.get('schema')!r}")
    if result_doc.get("tengoku_repo") != repo:
        problems.append(f"result is for {result_doc.get('tengoku_repo')!r}, not {repo}")
    if result_doc.get("tengoku_sha") != sha:
        problems.append(f"result is for {result_doc.get('tengoku_sha')!r}, not {sha}")
    if run_id is not None and str(result_doc.get("sandbox_run")) != str(run_id):
        problems.append(f"result sandbox_run {result_doc.get('sandbox_run')!r} does not match downloaded run {run_id}")
    if result_doc.get("expected_sha256") != expected_sha256:
        problems.append("campaign was judged against an expectation that has changed since on sandbox main")
    if result_doc.get("run_job") != "success":
        problems.append(f"sandbox run job ended as {result_doc.get('run_job')!r}")
    v = result_doc.get("verdict") if isinstance(result_doc.get("verdict"), dict) else {}
    # Strictly JSON boolean True (`"true"` or `1` must never pass)
    if result_doc.get("ok") is not True or v.get("ok") is not True:
        raw_failures = v.get("failures") if isinstance(v.get("failures"), list) else []
        detail = "; ".join(str(x) for x in raw_failures if x) or "no reason recorded"
        problems.append(f"campaign failed: {detail}")
    if problems:
        return False, " | ".join(problems)
    enforced = v.get("enforced") if isinstance(v.get("enforced"), list) else []
    skipped = v.get("skipped") if isinstance(v.get("skipped"), list) else []
    recorded_run = result_doc.get("sandbox_run") or "?"
    return True, f"attested sandbox campaign ({SANDBOX_REPO} run {recorded_run}: enforced {enforced}, skipped {skipped})"


def _load_sandbox_expected_sha256(sandbox: str) -> tuple[str | None, str]:
    proc = subprocess.run(
        ["gh", "api", f"repos/{sandbox}/contents/{SANDBOX_EXPECTED_PATH}?ref=main"],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        return None, f"{sandbox} has no {SANDBOX_EXPECTED_PATH} on main yet"
    try:
        payload = json.loads(proc.stdout)
        raw = base64.b64decode(str(payload.get("content") or ""))
    except (ValueError, TypeError):
        return None, f"malformed {SANDBOX_EXPECTED_PATH} metadata from {sandbox}"
    if not raw:
        return None, f"empty {SANDBOX_EXPECTED_PATH} from {sandbox}"
    return hashlib.sha256(raw).hexdigest(), ""


def _find_campaign_run(sandbox: str, sha: str) -> tuple[int | None, str | None, str | None]:
    """Return `(run_id, status, error)` for the newest `main`-branch `campaign <sha>` workflow run in `sandbox`."""
    proc = subprocess.run(
        [
            "gh",
            "run",
            "list",
            "-R",
            sandbox,
            "--workflow",
            SANDBOX_WORKFLOW,
            "--branch",
            "main",
            "--limit",
            "250",
            "--json",
            "databaseId,displayTitle,status,headBranch",
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        err = _first_err_line(proc.stderr, proc.stdout, "gh run list failed", max_len=160)
        return None, None, f"could not list {SANDBOX_WORKFLOW} runs in {sandbox}: {err}"
    try:
        rows = json.loads(proc.stdout)
    except ValueError:
        return None, None, f"malformed run list JSON from {sandbox}"
    if not isinstance(rows, list):
        return None, None, f"unexpected run list payload from {sandbox}"
    want_title = f"campaign {sha}"
    for row in rows:
        if not isinstance(row, dict) or row.get("displayTitle") != want_title:
            continue
        branch = row.get("headBranch")
        if branch is not None and branch != "main":
            continue
        rid = row.get("databaseId")
        st = row.get("status")
        if isinstance(rid, int) and not isinstance(rid, bool) and isinstance(st, str):
            return rid, st, None
    return None, None, None


def fetch_and_verify_sandbox_campaign(
    repo: str,
    sha: str,
    sandbox: str = SANDBOX_REPO,
    max_wait_s: int = WAIT_FINISH_LIMIT_S,
    start_limit_s: int = WAIT_START_LIMIT_S,
    poll_interval_s: int = POLL_INTERVAL_S,
    sleep_fn: Callable[[float], None] = time.sleep,
) -> tuple[bool, str]:
    """Wait for `sandbox`'s `campaign.yml` run for `sha`, verify its Sigstore SLSA v1 provenance attestation, and check `result.json`."""
    if not SHA_RE.fullmatch(sha):
        return False, "head SHA is not a 40-character lowercase hex commit"
    if not REPO_RE.fullmatch(sandbox) or not REPO_RE.fullmatch(repo):
        return False, "invalid repository identifier"

    expected_sha256, exp_err = _load_sandbox_expected_sha256(sandbox)
    if expected_sha256 is None:
        return False, exp_err

    waited = 0
    completed_run_id: int | None = None
    while True:
        run_id, status, list_err = _find_campaign_run(sandbox, sha)
        if list_err is not None:
            return False, list_err
        if run_id is not None and status == "completed":
            completed_run_id = run_id
            break
        if max_wait_s <= 0:
            if run_id is None:
                return False, f"no sandbox campaign found for {sha[:8]} in {sandbox}"
            return False, f"sandbox campaign {run_id} for {sha[:8]} is still {status}"
        if run_id is None and waited >= start_limit_s:
            return False, f"no sandbox campaign started for {sha[:8]} in {sandbox} after {waited}s"
        if waited >= max_wait_s:
            return False, f"sandbox campaign {run_id} for {sha[:8]} did not finish within {max_wait_s}s"
        print(f"waiting for sandbox campaign ({waited}s): run={run_id or 'none'} status={status or 'pending'}", flush=True)
        sleep_fn(poll_interval_s)
        waited += poll_interval_s

    with tempfile.TemporaryDirectory(prefix="tg-campaign-att-") as tmpdir:
        dl = subprocess.run(
            ["gh", "run", "download", str(completed_run_id), "-R", sandbox, "-n", f"result-{sha}", "-D", tmpdir],
            capture_output=True,
            text=True,
            check=False,
        )
        result_file = Path(tmpdir) / "result.json"
        if dl.returncode != 0 or not result_file.is_file():
            return False, f"sandbox campaign run {completed_run_id} left no result-{sha} artifact"

        att = subprocess.run(
            [
                "gh",
                "attestation",
                "verify",
                str(result_file),
                "-R",
                sandbox,
                "--signer-workflow",
                f"{sandbox}/.github/workflows/{SANDBOX_WORKFLOW}",
                "--source-ref",
                "refs/heads/main",
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        if att.returncode != 0:
            detail = _first_err_line(att.stderr, att.stdout, "verification failed", max_len=180)
            return False, f"Sigstore attestation verification failed on run {completed_run_id}: {detail}"

        try:
            result_doc = json.loads(result_file.read_text(encoding="utf-8"))
        except ValueError:
            return False, f"malformed result.json in run {completed_run_id}"

    return verify_campaign_result(result_doc, repo, sha, expected_sha256, run_id=completed_run_id)


def gh_list(path: str) -> list[dict]:
    """every element of a paginated list endpoint (`--jq '.[]'` prints one compact JSON object per line, whatever the page count)"""
    out = subprocess.run(["gh", "api", path, "--paginate", "--jq", ".[]"], capture_output=True, text=True, check=True).stdout
    return [json.loads(line) for line in out.splitlines() if line.strip()]


def tree_files(root: Path) -> dict[str, str]:
    """the workflows and scripts of the checkout (the BASE branch on pull_request_target), as {repository path: text}"""
    files: dict[str, str] = {}
    for sub in (".github/workflows", "scripts"):
        for p in (root / sub).rglob("*"):
            rel = p.relative_to(
                root
            ).as_posix()  # the test is on the path inside the checkout: a checkout that itself sits under a folder named tests must not lose every file
            if p.is_file() and p.suffix in {".py", ".sh", ".mjs", ".yml", ".yaml"} and "/tests/" not in "/" + rel:
                files[rel] = p.read_text(errors="replace")
    return files


def verdict(
    changed: list[str],
    files: dict[str, str],
    reviews: list[dict],
    approver: str,
    sha: str,
    campaign: tuple[bool, str] | None = None,
) -> tuple[bool, str]:
    ci = ci_paths.ci_files(changed, files)
    if not ci:
        return True, "not a CI-class change: no campaign needed"
    listing = "; ".join(f"{p} ({why})" for p, why in sorted(ci.items())[:8]) + (" …" if len(ci) > 8 else "")
    reason, problems = waiver(reviews, approver, sha)
    if reason:
        return True, f"CI-class change, waived by {approver}: {reason}\n  {listing}"
    if campaign is not None:
        camp_ok, camp_msg = campaign
        if camp_ok:
            return True, f"CI-class change, verified by {camp_msg}\n  {listing}"
    details: list[str] = []
    if campaign is not None:
        details.append(f"campaign: {campaign[1]}")
    if problems:
        details.append("refused: " + "; ".join(problems))
    why = ("; " + "; ".join(details)) if details else ""
    return False, (
        f"a CI-class change needs an attested sandbox campaign for {sha[:8]} or a waiver by {approver}{why}.\n"
        f"  CI-class files: {listing}\n"
        f"  Either wait for/dispatch `{SANDBOX_WORKFLOW}` in `{SANDBOX_REPO}`, or have `{approver}` review this commit with `campaign-waiver: <reason>` (docs/campaign-gate.md)."
    )


def main() -> int:
    pr, repo, sha = os.environ["PR"], os.environ["REPO"], os.environ["SHA"]
    wait_s = int(os.environ.get("TENGOKU_CAMPAIGN_WAIT_SECONDS", str(WAIT_FINISH_LIMIT_S)))
    # a rename out of a CI-class path changes that path too
    changed = [n for f in gh_list(f"repos/{repo}/pulls/{pr}/files") for n in (f["filename"], f.get("previous_filename")) if n]
    reviews = gh_list(f"repos/{repo}/pulls/{pr}/reviews")
    root = Path(os.environ.get("TENGOKU_CI_ROOT") or Path(__file__).resolve().parents[2])
    files = tree_files(root)

    campaign_outcome: tuple[bool, str] | None = None
    if ci_paths.ci_files(changed, files):
        reason, _ = waiver(reviews, APPROVER, sha)
        if not reason:
            campaign_outcome = fetch_and_verify_sandbox_campaign(repo, sha, max_wait_s=wait_s)

    ok, message = verdict(changed, files, reviews, APPROVER, sha, campaign=campaign_outcome)
    print(message)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
