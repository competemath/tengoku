# Releases

There are four kinds of release on the repository's Releases page. Know which one you are looking at:

| Kind | Tag | Made by | What it holds |
| --- | --- | --- | --- |
| **Dataset snapshot** | `vX.Y.Z` (today: `v1.0.0`; [schema 2](v2.md) is ready and is cut by a maintainer as `2.0.0`) | `.github/workflows/snapshot.yml`, on demand. No cadence is promised: a scheduled check runs on the 1st of each month, and `v1.0.0` is still the only snapshot published | `tengoku-dataset.jsonl.gz` (every trusted record), `snapshot.json` (commit, toolchain, counts, the dataset's sha256) and `CITATION.cff`. Cited by DOI. |
| **Source release** | `source-vX.Y.Z` (none yet) | `.github/workflows/release.yml`, on demand | The buildable tree, its bill of materials, the manifest of its compiled cache, the independent check's report and the changelog (below). |
| **Nightly cache** | `cache-<timestamp>`, `cache-latest` (pointer) | `.github/workflows/build.yml` | The compiled tree in parts, for `scripts/cache.sh get`. Not a version of the library: it is `main` on a given night. The newest five are kept, and any cache a source release names, for good (its notes say `kept-for=source-vX.Y.Z`). A release run that stops before publishing takes its mark back (`scripts/cache.sh unkeep`), so a failed attempt keeps nothing. |
| **Cache deltas** | `lake-deltas-cache-<timestamp>` (pre-release, one per nightly cache) | the merge queue ([the delta store](testing.md#the-delta-store)) | One small attested file per merge, `d-<commit>.tar.zst`: what changed since that nightly cache. (`cache-topups` is the retired [top-up](topups.md) design.) |

The rest of this page describes the **source release** that `.github/workflows/release.yml` cuts (source archive, bill of
materials, cache manifest, axiom report, changelog). As of 2026-12-07 that workflow has not been run on this repository, so no
published release carries those assets. Until one exists, pin a commit (the `commit` in `snapshot.json` or in
`cache-latest.json`), not a version.

A version is one commit. The dataset release `vX.Y.Z` and the source release `source-vX.Y.Z` of the same version are cut from
the same commit: `release.yml` takes the commit from the dataset release's `snapshot.json` when that release exists, and refuses
another. The two kinds have different tags, so neither can take the other's (`snapshot.yml` cuts `vX.Y.Z` from the head of `main`;
cut the dataset release first, when the newest nightly cache and the independent check are of that same commit, then the source
release with the commit left empty).

A source release is a version of the library you can pin, verify and build on. It is cut by
`.github/workflows/release.yml` from a commit of `main` that the nightly build has already compiled and
published, so every release comes with a compiled cache built from exactly its commit. The commit must also
have passed the independent check (`.github/workflows/independent-check.yml`, nightly and on demand, in shards: [testing](testing.md#the-independent-check)): every
declaration of the tree exported with lean4export and type-checked again by
[nanoda](https://github.com/ammkrn/nanoda_lib), a kernel that shares no code with Lean, and every trusted record
shown, from the same export, to rest only on `propext`, `Classical.choice` and `Quot.sound`. To release a commit
the nightly run did not cover: `gh workflow run independent-check.yml -f commit=<sha>`, then release.

| Asset | What it is |
| --- | --- |
| `tengoku-<v>-source.tar.gz` | The buildable tree at the release commit: `Tengoku/`, the root modules, the Lake and toolchain files, the licences and `SEED.md`. |
| `tengoku-<v>.cdx.json` | The bill of materials (CycloneDX 1.5): the Lean toolchain, every package the tree was seeded from, and every library whose records the tree holds. A seeded package and a library the tree compiles carry their exact commit; a licence is listed where the registry names one, and a library with no corpus (CompeteMath's own problems) is listed as data, with no version. |
| `tengoku-<v>-cache.json` | The compiled cache built from the release commit: its release tag and the SHA-256 digest of each part. |
| `tengoku-<v>-independent-check.json` | The axiom report: the independent check's verdict on the release commit. It lists how many declarations nanoda type-checked again (and with which axioms admitted), which axioms the export declares, every constant resting on an axiom other than `propext`, `Classical.choice` and `Quot.sound`, and how many trusted records rest only on those three. It also carries the run that produced it and the pinned lean4export and nanoda commits. |
| `CHANGELOG-<v>.md` | The PRs merged since the previous release. |

## Verifying a release

Every asset carries a build-provenance attestation, signed through GitHub's Sigstore instance by the release
workflow on this repository. The bill of materials also carries an SBOM attestation bound to the source archive.
With the [GitHub CLI](https://cli.github.com/):

```bash
v=v2.0.0
gh release download "source-$v" -R competemath/tengoku
for f in tengoku-$v-source.tar.gz tengoku-$v.cdx.json tengoku-$v-cache.json tengoku-$v-independent-check.json CHANGELOG-$v.md; do
  gh attestation verify "$f" -R competemath/tengoku --signer-workflow competemath/tengoku/.github/workflows/release.yml
done
gh attestation verify tengoku-$v-source.tar.gz -R competemath/tengoku --predicate-type https://cyclonedx.org/bom
```

A file that was changed after the release, or published by anything other than the release workflow, fails.

## Using the compiled cache

The cache parts are assets of the release named in `tengoku-<v>-cache.json`, a nightly cache that the nightly pruning
never deletes once a source release names it. Each part has its own build-provenance attestation from the nightly build (`.github/workflows/build.yml`), and its digest must match the manifest:

```bash
tag=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["cache"])' "tengoku-$v-cache.json")
gh release download "$tag" -R competemath/tengoku -p 'tengoku-cache.tar.zst.part-*'
for f in tengoku-cache.tar.zst.part-*; do
  gh attestation verify "$f" -R competemath/tengoku --signer-workflow competemath/tengoku/.github/workflows/build.yml
done
python3 - "tengoku-$v-cache.json" <<'PY'
import hashlib, json, sys
m = json.load(open(sys.argv[1]))
for p in m["parts"]:
    got = "sha256:" + hashlib.sha256(open(p["name"], "rb").read()).hexdigest()
    assert got == p["digest"], f"{p['name']}: {got} is not {p['digest']}"
print("every part matches the manifest")
PY
checkout=path/to/your/tengoku/checkout   # a checkout of the release commit
mkdir -p "$checkout/.lake"
cat tengoku-cache.tar.zst.part-* | zstd -d | tar -x -C "$checkout/.lake"
```

`scripts/cache.sh get` does the same for a checkout of the repository, and refuses parts without an attestation
when `TENGOKU_VERIFY=require`.

## What a release promises

It promises that the files are exactly what the release workflow produced from the named commit of `main`, that
the cache was compiled from that commit by the nightly build, and that the bill of materials lists what the tree
was made from. The commit itself passed every gate on its way to `main`. The nightly build and the independent
check (`.github/workflows/independent-check.yml`) compile and re-check the tree.

What a version promises over time (what stays, what may change, Lean versions) is in [stability](stability.md).
