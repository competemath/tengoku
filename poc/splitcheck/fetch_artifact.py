#!/usr/bin/env python3
"""Fetch one artifact of a run, however slow or broken the connection is.

    GH_TOKEN=... fetch_artifact.py --run RUN_ID --name NAME --out DIR [--repo OWNER/NAME] [--minutes 60]

actions/download-artifact and `gh run download` fetch an artifact as one stream; when it breaks they start again
from the first byte, and the action gives up after 5 tries. 12-07, run 47917891590: the same 7.7 GB took 51 s on one
runner and 1,185 s on another, and on a third it failed, which cost the run that chunk. Here the artifact is fetched
in blocks over several connections. A block whose connection breaks or crawls goes on from the byte it reached, over
a new connection and a fresh link, until the time is up; nothing that arrived is fetched twice. The file is used only
if its sha256 is the one GitHub recorded at upload. Needs the standard library only.
"""
import argparse
import hashlib
import http.client
import json
import os
import random
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

BLOCK = int(os.environ.get("FETCH_BLOCK_MB", "64")) << 20
THREADS = int(os.environ.get("FETCH_THREADS", "8"))
SLOW_SECONDS, SLOW_BYTES = 30, 4 << 20  # under 4 MB in 30 s: hang up and ask again
BREAK = float(os.environ.get("FETCH_TEST_BREAK", "0"))  # tests: the chance that a read breaks the connection


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *a, **k):
        return None


def api(path, follow=True):
    req = urllib.request.Request("https://api.github.com/" + path, headers={
        "Authorization": "Bearer " + os.environ["GH_TOKEN"], "Accept": "application/vnd.github+json", "User-Agent": "fetch-artifact"})
    if follow:
        with urllib.request.urlopen(req, timeout=60) as r:
            return json.load(r)
    try:
        urllib.request.build_opener(NoRedirect).open(req, timeout=60).close()
    except urllib.error.HTTPError as e:
        if e.code in (301, 302, 307, 308):
            return e.headers["Location"]
        raise
    raise OSError("no redirect to the artifact's storage")


def patiently(what, f, deadline):
    wait = 2
    while True:
        try:
            return f()
        except urllib.error.HTTPError as e:
            if e.code in (401, 404, 410):  # waiting will not help
                sys.exit(f"fetch: {what}: HTTP {e.code}")
            err = f"HTTP {e.code}"
        except (OSError, http.client.HTTPException, ValueError) as e:
            err = type(e).__name__
        if time.time() + wait > deadline:
            sys.exit(f"fetch: {what}: {err}; out of time")
        print(f"fetch: {what}: {err}; again in {wait} s", file=sys.stderr)
        time.sleep(wait)
        wait = min(wait * 2, 60)


class Fetch:
    def __init__(self, repo, art, path, deadline):
        self.repo, self.art, self.deadline = repo, art, deadline
        self.size = art["size_in_bytes"]
        self.fd = os.open(path, os.O_RDWR | os.O_CREAT | os.O_TRUNC, 0o644)
        os.ftruncate(self.fd, self.size)
        self.todo = list(range(0, self.size, BLOCK))[::-1]
        self.lock, self.url, self.url_at = threading.Lock(), None, 0.0
        self.got = self.breaks = 0
        self.late = False

    def link(self, bad=None):
        """The signed link to the storage (good for about 10 minutes, never printed); a new one if `bad` is it."""
        with self.lock:
            if self.url is None or self.url == bad or time.time() - self.url_at > 300:
                self.url = api(f"repos/{self.repo}/actions/artifacts/{self.art['id']}/zip", follow=False)
                self.url_at = time.time()
            return self.url

    def block(self, start):
        at, end, wait = start, min(start + BLOCK, self.size), 1
        while at < end:
            if time.time() > self.deadline:
                self.late = True
                return
            url, began = None, at
            try:
                url = self.link()
                u = urllib.parse.urlsplit(url)
                c = http.client.HTTPSConnection(u.netloc, timeout=SLOW_SECONDS)
                try:
                    c.request("GET", u.path + "?" + u.query, headers={"Range": f"bytes={at}-{end - 1}"})
                    r = c.getresponse()
                    if r.status != 206 or not (r.getheader("Content-Range") or "").startswith(f"bytes {at}-"):
                        raise OSError(f"HTTP {r.status}")
                    t, n = time.time(), 0
                    while at < end:
                        b = r.read1(min(1 << 20, end - at))
                        if not b or random.random() < BREAK:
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
                finally:
                    c.close()
            except (OSError, http.client.HTTPException) as e:
                with self.lock:
                    self.breaks += 1
                    k = self.breaks
                if k <= 20 or k % 100 == 0:
                    print(f"fetch: break {k}, block {start // BLOCK} at {at - start >> 20} MB: {type(e).__name__} {e if isinstance(e, OSError) and not isinstance(e, urllib.error.URLError) else ''}", file=sys.stderr)
                try:
                    self.link(bad=url)
                except (OSError, http.client.HTTPException):
                    pass
                wait = 1 if at > began else min(wait * 2, 30)
                time.sleep(wait * (0 if BREAK else 1) * (0.5 + random.random()))

    def worker(self):
        while not self.late:
            with self.lock:
                if not self.todo:
                    return
                start = self.todo.pop()
            try:
                self.block(start)
            except BaseException as e:  # a full disk, or a fault of this script: not a matter for another try
                print(f"fetch: {type(e).__name__}: {e}", file=sys.stderr)
                self.late = True

    def run(self):
        ts = [threading.Thread(target=self.worker, daemon=True) for _ in range(min(THREADS, max(1, len(self.todo))))]
        [t.start() for t in ts]
        said = time.time()
        while any(t.is_alive() for t in ts):
            time.sleep(0.2)
            if time.time() - said > 60:
                said = time.time()
                print(f"fetch: {self.got / 1e9:.2f} of {self.size / 1e9:.2f} GB, {self.breaks} breaks", file=sys.stderr)
        os.close(self.fd)
        return not self.late and self.got == self.size


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--run", required=True)
    ap.add_argument("--name", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--repo", default=os.environ.get("GITHUB_REPOSITORY"))
    ap.add_argument("--minutes", type=float, default=60)
    a = ap.parse_args()
    t0, deadline = time.time(), time.time() + a.minutes * 60
    q = f"repos/{a.repo}/actions/runs/{a.run}/artifacts?per_page=100&name=" + urllib.parse.quote(a.name)
    found = [x for x in patiently("the list", lambda: api(q), deadline)["artifacts"] if x["name"] == a.name and not x["expired"]]
    if not found:
        sys.exit(f"fetch: run {a.run} has no artifact named {a.name} (or it has expired)")
    art = max(found, key=lambda x: x["created_at"])
    want = art.get("digest") or ""
    if not want.startswith("sha256:"):
        sys.exit("fetch: GitHub gives no sha256 for this artifact")
    os.makedirs(a.out, exist_ok=True)
    z = os.path.join(a.out, f".fetch-{art['id']}.zip")
    try:
        for attempt in (1, 2):
            f = Fetch(a.repo, art, z, deadline)
            if not f.run():
                sys.exit(f"fetch: only {f.got} of {f.size} bytes after {time.time() - t0:.0f} s, {f.breaks} breaks")
            secs = time.time() - t0
            with open(z, "rb") as fh:
                h = hashlib.sha256()
                while b := fh.read(1 << 22):
                    h.update(b)
            if "sha256:" + h.hexdigest() == want:
                break
            print(f"fetch: attempt {attempt}: the sha256 is not the recorded one", file=sys.stderr)
        else:
            sys.exit("fetch: the sha256 is wrong twice over")
        with zipfile.ZipFile(z) as zf:
            zf.extractall(a.out)
            n = len(zf.namelist())
    finally:
        if os.path.exists(z):
            os.remove(z)
    print(f"fetched {a.name}: {f.size / 1e6:.1f} MB in {secs:.0f} s ({f.breaks} breaks), sha256 as recorded, {n} files; {time.time() - t0:.0f} s with checking and unpacking")


if __name__ == "__main__":
    main()
