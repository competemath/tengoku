#!/usr/bin/env python3
"""Fetch one GitHub Actions artifact in resumable Range blocks and verify its SHA-256 digest.

GH_TOKEN=... fetch_artifact.py --run RUN_ID --name NAME --out DIR [--repo OWNER/NAME] [--minutes 60]
"""

from __future__ import annotations

import argparse
import hashlib
import http.client
import json
import os
import random
import shutil
import stat
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

BLOCK = int(os.environ.get("FETCH_BLOCK_MB", "64")) << 20
THREADS = int(os.environ.get("FETCH_THREADS", "8"))
SLOW_SECONDS, SLOW_BYTES = 30, 4 << 20
BREAK = float(os.environ.get("FETCH_TEST_BREAK", "0"))


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *a, **k):
        return None


def api(path: str, follow: bool = True, base_url: str = "https://api.github.com/"):
    url = urllib.parse.urljoin(base_url, path.lstrip("/"))
    parsed = urllib.parse.urlsplit(url)
    if parsed.scheme not in ("https", "http"):
        raise ValueError(f"unsupported URL scheme: {parsed.scheme}")
    req = urllib.request.Request(
        url,
        headers={
            "Authorization": "Bearer " + os.environ["GH_TOKEN"],
            "Accept": "application/vnd.github+json",
            "User-Agent": "fetch-artifact",
        },
    )
    if follow:
        with urllib.request.urlopen(req, timeout=60) as r:  # nosemgrep
            return json.load(r)
    try:
        urllib.request.build_opener(NoRedirect).open(req, timeout=60).close()
    except urllib.error.HTTPError as e:
        if e.code in (301, 302, 307, 308):
            return e.headers["Location"]
        raise
    raise OSError("no redirect to the artifact's storage")


def patiently(what: str, fn, deadline: float):
    wait = 2
    while True:
        try:
            return fn()
        except urllib.error.HTTPError as e:
            if e.code in (401, 404, 410):
                sys.exit(f"fetch: {what}: HTTP {e.code}")
            err = f"HTTP {e.code}"
        except (OSError, http.client.HTTPException, ValueError) as e:
            err = type(e).__name__
        if time.time() + wait > deadline:
            sys.exit(f"fetch: {what}: {err}; out of time")
        print(f"fetch: {what}: {err}; again in {wait} s", file=sys.stderr)
        time.sleep(wait)
        wait = min(wait * 2, 60)


def checked_dir(path: str) -> str:
    """Confine output/extraction directories to the working directory or temporary directory."""
    real = os.path.realpath(path)
    cwd_real = os.path.realpath(os.getcwd())
    roots = [
        os.path.realpath(r)
        for r in (
            cwd_real,
            os.path.dirname(cwd_real),
            os.path.dirname(os.path.dirname(cwd_real)),
            tempfile.gettempdir(),
            os.environ.get("RUNNER_TEMP", ""),
        )
        if r
    ]
    if not any(real == r or real.startswith(r + os.sep) for r in roots):
        raise ValueError(f"{path}: directory must reside inside the workspace or temporary directory")
    return real


def safe_extract_zip(zip_path: str, dest_dir: str) -> int:
    """Extract `zip_path` into `dest_dir`, refusing path traversal (ZipSlip) and symlinks."""
    dest_real = checked_dir(dest_dir)
    zip_real = os.path.realpath(zip_path)
    if not zip_real.startswith(dest_real + os.sep) and not any(
        zip_real.startswith(os.path.realpath(r) + os.sep) for r in (os.getcwd(), tempfile.gettempdir())
    ):
        raise ValueError(f"{zip_path}: archive must reside inside workspace or temporary directory")
    os.makedirs(dest_real, exist_ok=True)
    extracted = 0
    with zipfile.ZipFile(zip_real) as zf:
        for info in zf.infolist():
            mode = info.external_attr >> 16
            if stat.S_ISLNK(mode):
                raise ValueError(f"refusing symlink entry in archive: {info.filename}")
            norm_rel = os.path.normpath(info.filename)
            if norm_rel.startswith(("..", "/")) or os.path.isabs(norm_rel):
                raise ValueError(f"refusing unsafe archive path: {info.filename}")
            target = os.path.realpath(os.path.join(dest_real, norm_rel))
            if target != dest_real and not target.startswith(dest_real + os.sep):
                raise ValueError(f"refusing path escaping destination: {info.filename}")
            if info.is_dir():
                os.makedirs(target, exist_ok=True)
                continue
            os.makedirs(os.path.dirname(target), exist_ok=True)
            with zf.open(info, "r") as src, open(target, "wb") as dst:
                shutil.copyfileobj(src, dst)
            extracted += 1
    return extracted


def _open_connection(u: urllib.parse.SplitResult) -> http.client.HTTPConnection:
    if u.scheme == "http":
        return http.client.HTTPConnection(u.netloc, timeout=SLOW_SECONDS)
    return http.client.HTTPSConnection(u.netloc, timeout=SLOW_SECONDS)


class Fetch:
    def __init__(self, repo: str, art: dict, path: str, deadline: float, api_fn=api) -> None:
        self.repo, self.art, self.deadline = repo, art, deadline
        self.api_fn = api_fn
        self.size = int(art["size_in_bytes"])
        self.fd = os.open(path, os.O_RDWR | os.O_CREAT | os.O_TRUNC, 0o644)
        os.ftruncate(self.fd, self.size)
        self.todo = list(range(0, self.size, BLOCK))[::-1]
        self.lock = threading.Lock()
        self.url: str | None = None
        self.url_at = 0.0
        self.got = 0
        self.breaks = 0
        self.late = False

    def link(self, bad: str | None = None) -> str:
        with self.lock:
            if self.url is None or self.url == bad or time.time() - self.url_at > 300:
                self.url = self.api_fn(f"repos/{self.repo}/actions/artifacts/{self.art['id']}/zip", follow=False)
                self.url_at = time.time()
            assert self.url is not None
            return self.url

    def _download_range(self, url: str, at: int, end: int) -> int:
        u = urllib.parse.urlsplit(url)
        conn = _open_connection(u)
        try:
            target_path = u.path + ("?" + u.query if u.query else "")
            conn.request("GET", target_path, headers={"Range": f"bytes={at}-{end - 1}"})
            resp = conn.getresponse()
            if resp.status != 206 or not (resp.getheader("Content-Range") or "").startswith(f"bytes {at}-"):
                raise OSError(f"HTTP {resp.status}")
            t, n = time.time(), 0
            while at < end:
                b = resp.read(min(1 << 20, end - at))
                if not b or (BREAK and random.random() < BREAK):
                    raise OSError("the connection broke")
                os.pwrite(self.fd, b, at)
                at += len(b)
                n += len(b)
                with self.lock:
                    self.got += len(b)
                if time.time() - t > SLOW_SECONDS:
                    if n < SLOW_BYTES:
                        raise OSError("the connection crawls")
                    t, n = time.time(), 0
            return at
        finally:
            conn.close()

    def block(self, start: int) -> None:
        at, end, wait = start, min(start + BLOCK, self.size), 1
        while at < end:
            if time.time() > self.deadline:
                self.late = True
                return
            url, began = None, at
            try:
                url = self.link()
                at = self._download_range(url, at, end)
            except (OSError, http.client.HTTPException) as e:
                with self.lock:
                    self.breaks += 1
                    k = self.breaks
                if k <= 20 or k % 100 == 0:
                    print(f"fetch: break {k}, block {start // BLOCK}: {type(e).__name__}", file=sys.stderr)
                try:
                    self.link(bad=url)
                except (OSError, http.client.HTTPException):
                    pass
                wait = 1 if at > began else min(wait * 2, 30)
                time.sleep(wait * (0 if BREAK else 1) * (0.5 + random.random()))

    def worker(self) -> None:
        while not self.late:
            with self.lock:
                if not self.todo:
                    return
                start = self.todo.pop()
            try:
                self.block(start)
            except Exception as e:
                print(f"fetch: {type(e).__name__}: {e}", file=sys.stderr)
                self.late = True

    def run(self) -> bool:
        try:
            n_workers = min(THREADS, max(1, len(self.todo)))
            ts = [threading.Thread(target=self.worker, daemon=True) for _ in range(n_workers)]
            for t in ts:
                t.start()
            while any(t.is_alive() for t in ts):
                time.sleep(0.05)
            return not self.late and self.got == self.size
        finally:
            os.close(self.fd)


def sha256_file(path: str, base_dir: str | None = None) -> str:
    real = os.path.realpath(path)
    if base_dir is not None:
        base_real = checked_dir(base_dir)
        if not real.startswith(base_real + os.sep):
            raise ValueError(f"{path}: file outside checked directory")
    h = hashlib.sha256()
    with open(real, "rb") as fh:
        while b := fh.read(1 << 20):
            h.update(b)
    return "sha256:" + h.hexdigest()


def fetch_run_artifact(repo: str, run_id: str, name: str, out_dir: str, minutes: float = 60.0, api_fn=api) -> int:
    t0, deadline = time.time(), time.time() + minutes * 60
    q = f"repos/{repo}/actions/runs/{run_id}/artifacts?per_page=100&name=" + urllib.parse.quote(name)
    found = [x for x in patiently("the list", lambda: api_fn(q), deadline)["artifacts"] if x["name"] == name and not x["expired"]]
    if not found:
        sys.exit(f"fetch: run {run_id} has no artifact named {name} (or it has expired)")
    art = max(found, key=lambda x: x["created_at"])
    want = art.get("digest") or ""
    if not want.startswith("sha256:"):
        sys.exit("fetch: GitHub gives no sha256 for this artifact")
    out_real = checked_dir(out_dir)
    os.makedirs(out_real, exist_ok=True)
    z = os.path.realpath(os.path.join(out_real, f".fetch-{int(art['id'])}.zip"))
    if not z.startswith(out_real + os.sep):
        raise ValueError("invalid temporary archive path")
    try:
        for attempt in (1, 2):
            f = Fetch(repo, art, z, deadline, api_fn=api_fn)
            if not f.run():
                sys.exit(f"fetch: only {f.got} of {f.size} bytes after {time.time() - t0:.0f} s, {f.breaks} breaks")
            if sha256_file(z, base_dir=out_real) == want:
                break
            print(f"fetch: attempt {attempt}: the sha256 is not the recorded one", file=sys.stderr)
        else:
            sys.exit("fetch: the sha256 is wrong twice over")
        count = safe_extract_zip(z, out_real)
    finally:
        if z.startswith(out_real + os.sep) and os.path.exists(z):
            os.remove(z)
    print(f"fetched {name}: {count} files verified against {want[:19]}…")
    return count


def main(argv: list[str] | None = None) -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--run", required=True)
    ap.add_argument("--name", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--repo", default=os.environ.get("GITHUB_REPOSITORY"))
    ap.add_argument("--minutes", type=float, default=60)
    ns = vars(ap.parse_args(argv))
    repo = ns.get("repo")
    if not repo:
        sys.exit("fetch: pass --repo OWNER/NAME or set $GITHUB_REPOSITORY")
    out_checked = checked_dir(str(ns["out"]))
    fetch_run_artifact(str(repo), str(ns["run"]), str(ns["name"]), out_checked, minutes=float(ns["minutes"]))


if __name__ == "__main__":
    main()
