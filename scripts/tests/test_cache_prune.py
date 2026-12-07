"""cache.sh prune: the nightly keeps the newest five caches, and never deletes a cache that a source release names.

release.yml points a source release's cache manifest (tengoku-<v>-cache.json) at one nightly cache release. With only the newest five
kept, that cache was deleted within five nights and the release's cache with it. release.yml now adds a line kept-for=<tag> to the
cache's notes; prune leaves such a cache and does not count it. `gh` is a shim: the releases come from a file, deletions are logged.
"""

import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

CACHE = Path(__file__).resolve().parents[1] / "cache.sh"

GH_SHIM = """#!/usr/bin/env bash
case "$1 $2" in
  "auth status") exit 0 ;;
  "release delete") echo "$3 $5" >> "$SHIM_DIR/deleted"; exit 0 ;;
esac
if [ "$1" = api ]; then
  echo "$2" >> "$SHIM_DIR/read"
  case "$2" in *"page=1") cat "$SHIM_DIR/releases" ;; *) echo "[]" ;; esac
  exit 0
fi
exit 1
"""


def cache(n: int, notes: str = "") -> dict:
    """The nth nightly cache (higher is newer), as the releases API lists it."""
    return {
        "tag_name": f"cache-202612{n:02d}T0300Z",
        "published_at": f"2026-12-{n:02d}T03:00:00Z",
        "body": f"commit={n:040x}\ntoolchain=leanprover/lean4:v4.34.0-rc2\n\nCompiled .lake/build{notes}",
    }


class Prune(unittest.TestCase):
    def prune(self, releases: list[dict], env: dict | None = None) -> tuple[list[str], list[str]]:
        """(the tags deleted, as `<tag> <repo>`; the API paths read)."""
        with tempfile.TemporaryDirectory() as d:
            bin_ = Path(d) / "bin"
            bin_.mkdir()
            for name, body in (("gh", GH_SHIM), ("zstd", "#!/usr/bin/env bash\nexit 0\n")):
                (bin_ / name).write_text(body)
                (bin_ / name).chmod(0o755)
            (Path(d) / "releases").write_text(json.dumps(releases))
            run_env = {**os.environ, "PATH": os.pathsep.join([str(bin_), os.environ["PATH"]]), "SHIM_DIR": d, "TENGOKU_REPO": "me/lib"}
            run_env.pop("TENGOKU_CACHE_KEEP", None)
            run_env.update(env or {})
            r = subprocess.run(["bash", str(CACHE), "prune"], env=run_env, capture_output=True, text=True)
            self.assertEqual(r.returncode, 0, r.stderr)
            logs = [Path(d) / "deleted", Path(d) / "read"]
            return tuple(sorted(p.read_text().splitlines()) if p.exists() else [] for p in logs)

    def test_all_but_the_newest_five_go_with_their_delta_stores(self):
        deleted, _ = self.prune([cache(n) for n in range(1, 9)] + [{"tag_name": "cache-latest", "body": ""}])
        olds = [f"cache-202612{n:02d}T0300Z" for n in (1, 2, 3)]
        self.assertEqual(deleted, sorted([f"{t} me/lib" for t in olds] + [f"lake-deltas-{t} me/lib" for t in olds]))

    def test_a_cache_a_source_release_names_is_never_deleted_and_does_not_count(self):
        releases = [cache(n, "\nkept-for=source-v2.0.0" if n in (1, 4) else "") for n in range(1, 9)]
        deleted, _ = self.prune(releases)
        # kept: 1 and 4 (named by a release); the newest five of the others: 3, 5, 6, 7, 8; deleted: 2
        self.assertEqual(deleted, ["cache-20261202T0300Z me/lib", "lake-deltas-cache-20261202T0300Z me/lib"])

    def test_an_empty_kept_for_line_keeps_nothing(self):
        deleted, _ = self.prune([cache(n, "\nkept-for=" if n == 1 else "") for n in range(1, 7)])
        self.assertIn("cache-20261201T0300Z me/lib", deleted)

    def test_the_caches_pruned_are_the_publishing_repositorys_not_the_ones_it_seeds_from(self):
        deleted, read = self.prune([cache(n) for n in range(1, 7)], {"TENGOKU_CACHE_SOURCE": "other/lib"})
        self.assertTrue(read and all(p.startswith("repos/me/lib/releases") for p in read), read)
        self.assertEqual(deleted, ["cache-20261201T0300Z me/lib", "lake-deltas-cache-20261201T0300Z me/lib"])

    def test_fewer_than_five_caches_delete_nothing(self):
        deleted, _ = self.prune([cache(n) for n in range(1, 4)])
        self.assertEqual(deleted, [])


GH_RELEASES_SHIM = """#!/usr/bin/env python3
# gh for `cache.sh unkeep`: the releases come from $SHIM_DIR/releases (a draft has "draft": true), edits are logged to $SHIM_DIR/edited;
# a tag listed in $SHIM_DIR/broken answers with a server error
import json, os, sys
d = os.environ["SHIM_DIR"]
rels = json.load(open(os.path.join(d, "releases")))
by_tag = {r["tag_name"]: r for r in rels}
a = sys.argv[1:]
if a[:2] == ["auth", "status"]:
    sys.exit(0)
if a[0] == "api":
    path = a[1]
    if "/releases/tags/" in path:
        tag = path.rsplit("/", 1)[1]
        if os.path.exists(os.path.join(d, "broken")) and tag in open(os.path.join(d, "broken")).read().split():
            sys.exit("HTTP 502: Bad Gateway")
        r = by_tag.get(tag)
        if r is None or (r.get("draft") and not r.get("draft_named")):
            sys.exit("gh: Not Found (HTTP 404)")
        print("true" if r.get("draft") else "false")
        sys.exit(0)
    print(json.dumps(rels) if path.endswith("page=1") else "[]")
    sys.exit(0)
if a[:2] == ["release", "view"]:
    print(by_tag[a[2]]["body"])
    sys.exit(0)
if a[:2] == ["release", "edit"]:
    notes = a[a.index("--notes") + 1]
    with open(os.path.join(d, "edited"), "a") as f:
        f.write(json.dumps([a[2], a[a.index("-R") + 1], notes]) + "\\n")
    sys.exit(0)
sys.exit("unexpected gh " + " ".join(a))
"""


def source(tag: str, draft: bool = False) -> dict:
    return {"tag_name": tag, "draft": draft, "body": "## Tengoku"}


class Unkeep(unittest.TestCase):
    """release.yml marks its cache before it builds anything, so pruning cannot delete the cache under the run. A run that stops
    before publishing (2026-12-07, Gitar on #1051: the independent check does not pass today, so the first attempts will) must not
    keep that cache for ever: it calls `unkeep <tag>` when it stops, and every run calls `unkeep` at its start."""

    def unkeep(self, releases: list[dict], *args: str, broken: str = "") -> tuple[subprocess.CompletedProcess, list[list[str]]]:
        """(the run; the edits, as [cache, repo, new notes])."""
        with tempfile.TemporaryDirectory() as d:
            bin_ = Path(d) / "bin"
            bin_.mkdir()
            for name, body in (("gh", GH_RELEASES_SHIM), ("zstd", "#!/usr/bin/env bash\nexit 0\n")):
                (bin_ / name).write_text(body)
                (bin_ / name).chmod(0o755)
            (Path(d) / "releases").write_text(json.dumps(releases))
            if broken:
                (Path(d) / "broken").write_text(broken)
            env = {**os.environ, "PATH": os.pathsep.join([str(bin_), os.environ["PATH"]]), "SHIM_DIR": d, "TENGOKU_REPO": "me/lib"}
            r = subprocess.run(["bash", str(CACHE), "unkeep", *args], env=env, capture_output=True, text=True)
            edited = Path(d) / "edited"
            return r, [json.loads(ln) for ln in edited.read_text().splitlines()] if edited.exists() else []

    def test_the_mark_of_a_release_that_was_not_published_is_taken_back_and_nothing_else(self):
        # 1: kept for a published release; 2: for one that never came (a failed run); 3: for a draft (a run that stopped at its attestations)
        releases = [
            cache(1, "\nkept-for=source-v2.0.0"),
            cache(2, "\nkept-for=source-v2.0.1"),
            cache(3, "\r\nkept-for=source-v2.0.2  \r\n"),  # notes edited on the web: \r\n, and a space after the tag
            cache(4),
            source("source-v2.0.0"),
            source("source-v2.0.2", draft=True),
        ]
        r, edited = self.unkeep(releases)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(sorted(e[0] for e in edited), ["cache-20261202T0300Z", "cache-20261203T0300Z"])
        for tag, repo, notes in edited:
            self.assertEqual(repo, "me/lib")
            self.assertNotIn("kept-for=", notes)
            self.assertTrue(notes.startswith("commit="), notes)  # the rest of the notes stay: the commit is how a cache is found
        self.assertIn("unkept cache-20261202T0300Z: source-v2.0.1 was not published", r.stdout)

    def test_a_draft_the_api_names_by_its_tag_is_not_published(self):
        # the API names no draft by its tag today (a 404, above); if it ever does, its answer says draft: true, and that is not published
        releases = [cache(1, "\nkept-for=source-v2.0.2"), {**source("source-v2.0.2", draft=True), "draft_named": True}]
        r, edited = self.unkeep(releases)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual([e[0] for e in edited], ["cache-20261201T0300Z"])

    def test_with_a_tag_only_that_releases_mark_is_taken_back(self):
        releases = [cache(1, "\nkept-for=source-v2.0.1"), cache(2, "\nkept-for=source-v2.0.2")]
        r, edited = self.unkeep(releases, "source-v2.0.2")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual([e[0] for e in edited], ["cache-20261202T0300Z"])

    def test_a_cache_kept_for_two_releases_loses_only_the_unpublished_ones_mark(self):
        releases = [cache(1, "\nkept-for=source-v2.0.0\nkept-for=source-v2.0.1"), source("source-v2.0.0")]
        r, edited = self.unkeep(releases)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(len(edited), 1)
        self.assertIn("\nkept-for=source-v2.0.0", edited[0][2])
        self.assertNotIn("source-v2.0.1", edited[0][2])

    def test_a_release_whose_state_cannot_be_read_keeps_its_mark_and_the_run_fails(self):
        # a server error is not "not published": taking the mark back would let pruning delete a published release's cache
        releases = [cache(1, "\nkept-for=source-v2.0.0"), source("source-v2.0.0")]
        r, edited = self.unkeep(releases, broken="source-v2.0.0")
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("cannot tell whether source-v2.0.0 is published", r.stderr)
        self.assertEqual(edited, [])

    def test_a_marked_cache_that_is_unkept_is_pruned_again(self):
        # the two halves together: after `unkeep`, the cache of the release that never came counts among the nightly ones again
        releases = [cache(n, "\nkept-for=source-v2.0.1" if n == 1 else "") for n in range(1, 7)]
        r, edited = self.unkeep(releases)
        self.assertEqual(r.returncode, 0, r.stderr)
        releases[0]["body"] = edited[0][2]
        deleted, _ = Prune.prune(self, releases)
        self.assertIn("cache-20261201T0300Z me/lib", deleted)


class ReleaseWorkflow(unittest.TestCase):
    def test_a_run_takes_back_stale_marks_first_and_its_own_when_it_stops_before_publishing(self):
        text = (CACHE.parents[1] / ".github" / "workflows" / "release.yml").read_text()
        pick = text.index("id: pick")
        self.assertLess(text.index("scripts/cache.sh unkeep\n", pick), text.index('kept-for=$TAG" <<< "$notes"', pick))
        last = text[text.rindex("- name:") :]
        self.assertIn("if: failure() || cancelled()", last)
        self.assertIn('scripts/cache.sh unkeep "$TAG"', last)
        self.assertIn("group: release", text)  # one run at a time: what makes the first `unkeep` safe


if __name__ == "__main__":
    unittest.main()
