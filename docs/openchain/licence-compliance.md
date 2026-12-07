# Licence compliance: recording, inquiries, remediation

The procedure for ISO/IEC 5230 (licence compliance). Roles are in [program.md](program.md).

## Responsibilities

The maintainer owns licence compliance, including every decision to register or remove a source. A contributor is
responsible for the licence of what they submit: each commit is signed off (Developer Certificate of Origin) and a
record's `source_url` and credit are required; the gate refuses a record whose source is not on the allow-list.

## How licences are recorded and enforced

- **Per source:** `schemas/sources.json` lists every source Tengoku takes from with its licence, corpora and intake
  libraries alike. A source is added, with its licence, in the same tooling pull request as the first record from it,
  and before an intake library ships. A copyleft licence is not accepted.
- **Per registration:** in that same pull request, a source under a licence other than Apache-2.0 gets a row with its
  copyright line in `LICENSE-THIRD-PARTY.md` section 2, and a source whose repository has a NOTICE file at the
  registered commit has it reproduced in `NOTICE`, unchanged, under a heading that names that commit (when the pin
  moves, it is taken again at the new commit). The `notices` check of the PR gate (`scripts/ci/notices_check.py`)
  checks all three for what each pull request adds, compares each reproduction a pull request adds or changes with the
  file at the commit its heading names, refuses a pull request that takes a reproduction out while its source is still
  registered or reproduces one file twice, refuses a `schemas/sources.json` that names a key twice (a JSON reader keeps
  the last and drops the first unseen), and fails on a source it cannot check (a corpus that is not on GitHub or not pinned to a full commit id,
  an intake manifest that pins no commit) instead of passing it unread; `python3 scripts/check_notices.py` checks the
  whole tree (`--upstream` reads the NOTICE
  files on GitHub). The 2026-12-05 review found 46 copyright lines, 19 NOTICE files and 3 intake libraries' licences
  missing, all added then.
- **Per record:** each record names its origin in `source_url` and its credit; a record and the module generated from it
  stay under that licence (`LICENSE-THIRD-PARTY.md` sections 1-3).
- **Gate checks:** the credit check and the secrets scans run on every pull request. The allow-list of sources and the
  content lint run on `content`, `tombstone` and `promotion` pull requests ([How Tengoku is tested](../testing.md)).
- **Notices:** `LICENSE-THIRD-PARTY.md` and `NOTICE` reproduce what the upstream licences require. They are attached to
  each nightly cache release and to the standing `cache-topups` release, which the nightly build adds them to: a
  `cache-topups` release created between nightlies can lack them until the next one, and releases published before
  2026-10-02 do not carry them. The dataset release `v1.0.0` does not carry them
  ([known gaps](README.md#known-gaps)).

## Inquiries

Anyone may ask a licence or attribution question by opening an issue titled "Licence inquiry" on
`competemath/tengoku`; if the matter should not be public, use the private reporting form on the Security tab and say it is
a licence matter. The maintainer aims to reply within seven days, and records any change it leads to.

## Reviewing and remediating a non-compliant case

When a licence problem is reported or found (a source's licence differs from the record, a file without the right to be
here, a copyleft licence in the mix):

1. **Withdraw first.** Stop the affected source: deregister it in `schemas/sources.json` (a tooling pull request), and remove its
   records and generated modules; the gate allows deleting a deregistered source's data.
2. **Decide.** Read the licence and the upstream statement. If the licence is permissive and compatible, restore the source
   with the correct licence recorded. If it is not, it stays out.
3. **Record.** Add the source, the licence and the reason to `LICENSE-THIRD-PARTY.md` section 4 (Removed sources), and a row
   to the review log.
4. **Tell the person who raised it.** Earlier commits stay in git history under their upstream licence; section 4 says so.

Past cases: `lean-wasm` (GPL-3.0) and `software-foundations-lean` (AGPL-3.0) were removed this way.
