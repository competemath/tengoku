# What a release promises

This page is what version 2 ([`v2.0.0`](https://github.com/competemath/tengoku/releases/tag/v2.0.0) and [`source-v2.0.0`](https://github.com/competemath/tengoku/releases/tag/source-v2.0.0), published 2026-12-25) and every later
release promise, and what they do not. Pin a numbered release rather than `main` whenever you need a stable dataset or build environment.

## What a version is

A version `X.Y.Z` is two releases cut from **one commit** of `main` ([releases](releases.md)):

| Release | Tag | Holds |
| --- | --- | --- |
| Dataset | `vX.Y.Z` | every trusted theorem in one file ([schema 2](v2.md)), its manifest and a DOI. This is what a paper cites |
| Source | `source-vX.Y.Z` | the buildable tree, its bill of materials, the manifest of its compiled cache, the independent check's report and the changelog |

The version number says what kind of change it is (`scripts/snapshot.py` decides it by comparing with the previous release):

| Change | Version |
| --- | --- |
| a new Lean toolchain, a dataset field removed or renamed, a new schema | major (`3.0.0`) |
| theorems added | minor (`2.1.0`) |
| corrections only: a proof, a credit, a licence | patch (`2.0.1`) |

## Promised

- **A release never changes.** Its files are attested by the workflow that made them and a tag is never moved or reused
  ([verifying a release](releases.md#verifying-a-release)). Only the notes gain a line, the DOI.
- **A release's environment stays.** A source release names the Lean toolchain it builds with (`lean-toolchain` in the archive)
  and a compiled cache built from exactly its commit. That cache is kept for good: the nightly pruning never deletes a cache
  that a source release names. `scripts/cache.sh get <commit>` or the release's cache manifest restores it.
- **The dataset's shape holds within a major version.** Fields can be added (and are optional); no field is removed or renamed
  and none changes meaning until the next major version ([schemas/dataset-v2.schema.json](../schemas/dataset-v2.schema.json)).
- **Every record of a version change is accounted for.** Between two dataset releases each record is `unchanged`, `corrected`,
  `moved`, `renamed`, `restated`, `removed` or `added`, never silently re-pointed ([the migration record](v2.md#the-migration-record));
  the release notes are built from that record and `python3 scripts/v2.py diff old new` recomputes it.
- **A `ref` names one record.** It is stable while what it names is: it changes only when a second record of the same name
  arrives (both get a tag; the migration record says `renamed`) or the record's statement changes. An `id`, when present, is
  the statement's [isnad](isnad.md) id: it names what the theorem states, not what it is called.
- **Migration is a tool, not a guess.** `scripts/v2.py migrate` turns a version 1 dataset into version 2, resolves version 1
  names, and rewrites renamed theorems in Lean sources as a patch, reporting what it cannot decide ([migrating](v2.md#migrating)).
- **Aggregate scope without compatibility bloat.** Tengoku is the complete verified aggregate: intake bundles prune only unreferenced upstream code outside the verified dependency closure, and caches omit `*.setup.json`, keeping one active revision per library with no in-tree compatibility shim modules (which would bloat `.olean` caches and collide under `import Tengoku.All`). Stability on Tengoku comes from immutable numbered releases plus external `scripts/v2.py` migration maps; curated canonical APIs and cross-version equivalence lenses live downstream in [Tengai](https://github.com/competemath/tengai) and [Tenro](https://github.com/competemath/tenro).
- **What a release says was checked, was.** A source release is cut only from a commit that the nightly build compiled and
  the independent check passed (a second kernel re-checked every declaration; every trusted record rests only on the three
  standard axioms); its report is an asset of the release.

## Not promised

- **`main` between releases**, the nightly caches (the newest five are kept), the `tentative` and `staging` tiers.
- **A theorem in every later version.** One can be removed (a retraction or a raze of its library) in any version; the
  release notes and the migration record say which. A tree-level migration record for Lean projects that import Tengoku
  modules (`data/migrations/`) is still [a proposal](migration-support.md).
- **An `id` on every record.** Version 2 carries ids where the tree's tags give them; records without one have a `ref`.
- **Fully qualified names.** `name` is the name as written in the source, relative to its namespace (see [v2](v2.md#what-this-does-not-do)).
- **Fixes to an old version.** A published version is not updated; a fix arrives in a later one.
- **The search service** (Leak) and the [search API](api.md) are services, not releases.

## Lean versions

Lean ships a new version about every five weeks and Mathlib follows within days. Tengoku does not follow each one: moving the
whole tree means recompiling it (tens of runner-hours) and porting every library, and theorem names change with Mathlib's.

- **One moving line.** `main` moves to a newer Lean version when a trial build on that version shows the libraries survive,
  about every second Lean release. A move is a new major version, with its migration record.
- **Frozen lines.** Every published major version stays downloadable and buildable with its own toolchain and cache, and is
  not updated.
- **Version 2 is on `leanprover/lean4:v4.34.0-rc2`**, the toolchain the tree has had since it was seeded.
