# Riemann Hypothesis export: first complete result (2 December 2026)

Run [46919160130](https://github.com/competemath/tengoku/actions/runs/46919160130) joined 54 accepted receipts and
matched the five theorems against the challenge. The files here are that run's `rh-record` artifact, unedited.

What it shows: the published export (sha256 `5ea74b91…244e`, 61.5 GB) was checked in 54 chunks on free 16 GB
runners by unmodified nanoda; the joined table has 1,484,733 names and only the axioms `propext`, `Quot.sound`,
`Classical.choice`; the five theorems of the release's `comparator.json` are proved with the statements of the
published challenge export (13,290 identical definitions, 40,431 identical statements, 0 differences).

What is wrong or weak in this record, to be put right by one clean run with the final tooling:

- `check.json` names nanoda commit `7aa17cf`. **That is wrong for these receipts.** It is the commit configured when
  the join ran. All 54 chunks were checked by nanoda `3a24072` (22 September 2026, the commit Tengoku pins), in runs
  46873815377, 46892589960 and 46905064741.
- The receipts predate the header-to-entries digest (`receipts_without_entries_digest: 54`).
- They come from three runs and two layouts of the workflow. In the first layout one runner was shut down (chunk 34's
  retry); with the memory cap and one declaration at a time, chunk 34 passed at 11.25 GB.
- `splitter_peak_rss_bytes` (13 GB) counts pages of the memory-mapped tables, which the system can drop at will; it is
  not memory the splitter needs.
- 43 of 54 chunks passed only on the old retry (proofs carried two levels deep), before the hints pass existed.
- The export and the challenge export were made by others. Their hashes match the published ones; nothing here
  rebuilds them from source.
