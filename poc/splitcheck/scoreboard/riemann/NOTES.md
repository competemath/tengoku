# Riemann Hypothesis export: the clean run (7-8 December 2026)

Run [47917891590](https://github.com/competemath/tengoku/actions/runs/47917891590), commit `385dcd74`. The files here
are that run's `rh-record` artifact, unedited. The first result (2 December, put together from three runs) is in
`first-run-46919160130/`; both runs give the same table, digest `622756aa…6429`.

What it shows: the published export (sha256 `5ea74b91…244e`, 61.5 GB) checked in 54 chunks on free 16 GB runners, every
chunk by one binary of unmodified nanoda (`7aa17cf`), no earlier receipt used. The joined table has 1,484,733 names.
Each of the five theorems rests on `propext`, `Quot.sound` and `Classical.choice` only, traced through about 1,478,200
declarations, and has the statement of the published challenge export.

What to know about it:

- **It took two attempts.** 53 chunks passed at the first; chunk 18's runner could not download the export and checked
  nothing. It was run again as a failed job of the same run and passed. No runner died.
- 43 of 54 chunks needed three passes: refused (the kernel wanted a theorem's proof), the hints pass, accepted.
- Highest kernel memory 6.19 GB (11.25 on 2 December). The slowest chunk, 28, was checked for 121 of its 150 minutes.
- Cost: 773 runner-minutes of checking (12.6 a GB), 1,450 in all.
- The export and the challenge export were made by others. Their hashes match the published ones; nothing here rebuilds
  them from source, and nothing here reads what the statements mean beyond comparing them with the challenge.
