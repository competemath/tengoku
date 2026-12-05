# OpenChain programme documents

This folder is the programme Tengoku is building towards an [OpenChain](https://openchainproject.org)
self-certification. **Tengoku does not conform to either specification yet**: the [known gaps](#known-gaps) are what
stands in the way. Each claim here names the file, workflow or setting that backs it. Two specifications are covered:

| Specification | What it covers | Where |
|---|---|---|
| ISO/IEC 18974:2023 (security assurance) | how vulnerabilities in what Tengoku ships and uses are found, handled and communicated | [program.md](program.md), [vulnerabilities.md](vulnerabilities.md), [threat-model.md](threat-model.md) |
| ISO/IEC 5230:2020 (licence compliance) | how the licences of what Tengoku contains are recorded, obeyed and enforced | [program.md](program.md), [licence-compliance.md](licence-compliance.md) |

Tengoku is a one-maintainer project with no funding. The programme is sized to that: most of it is automated checks
that run on every pull request and on a schedule, and the documents say plainly where a person is the only safeguard.
These pages describe what exists today. Where the repository falls short of them, or of a specification, the gap is
listed below rather than hidden.

## Known gaps

Last reviewed 2026-12-05 against the texts of both specifications. 5230 = ISO/IEC 5230, 18974 = ISO/IEC 18974.

| Gap | Requirement | State |
|---|---|---|
| Conformance declaration | 5230 3.6.1, 18974 4.4.1 | not written. Tengoku does not claim conformance, and is not on OpenChain's list of conforming organisations |
| Competence | 5230 3.1.2, 18974 4.1.2 | the competence each role needs is not written down; only security competence is self-assessed, licence competence is not |
| Funding and staffing | 5230 3.2.2, 18974 4.2.2 | none: one volunteer maintainer; see [program.md](program.md#staffing-and-funding) |
| Independent legal or security adviser | 5230 3.2.2.3, 18974 4.2.2 | none identified |
| Notices kept in step with the registry | 5230 3.4.1 | `scripts/check_notices.py` finds a missing licence, copyright line or NOTICE file, but runs only by hand, not in the PR gate. The 2026-12-05 review found 46 MIT copyright lines, 19 upstream NOTICE files and 3 intake libraries' licences missing; all were added then |
| Notices in every release | 5230 3.4.1 | the dataset release `v1.0.0` carries no licence files, and the source archive `release.yml` would build leaves out `NOTICE` |
| Archive of what was shipped | 5230 3.4.1.2 | no retention period: only the newest five nightly caches are kept |
| Contributions to other projects | 5230 3.5.1 | no policy |
| Bill of materials | 18974 4.3.1 | no source release has been cut, so no bill of materials has been published; `scripts/sbom.py` also leaves out the Python packages and Actions |
| Risk of a finding | 18974 4.3.2 | no method scores a finding's risk or impact |
| Triage of findings | 18974 4.3.2 | SonarQube Cloud's baseline vulnerabilities (mostly "CLI argument reaches a path or command" in CI scripts that only workflows call), and some code-scanning alerts, have no recorded decision yet |
| Lean components | 18974 4.1.5 | no detection method covers the Lean toolchain, Mathlib or the registered libraries; the [scope](program.md#scope-and-limits) leaves out the upstream libraries' own code |
| Independent check | 18974 4.1.5 | the nightly re-check of `main` by a second proof checker has not completed since 2026-10-12 (runs cancelled or failed) |
| Metrics and reviews | 18974 4.1.4 | the [metrics](program.md#metrics) have no targets |
| Upstream repositories that have gone | 5230 3.3.1 | `n-yamaguchi-0729/YamaguchiPapersFormalization` (modules in `Tengoku/YamaguchiPapers/`) is no longer public, so its licence and notices can no longer be checked |
