# The drip: state of the work

A steady loop of experiments toward one goal. This file is the loop's memory: read it first, update it last.

## Goal

An evolution of the emissary-archangel + Tengoku pipeline (theorems moving tentative -> staging -> trusted) that
**always eventually processes and trusts external content that is truly safe and good**, at a reasonable growth
rate, on the free GitHub runners (4 cores, 16 GB, ~145 GB disk, 6 hours a job).

## Rules

1. Nothing counts as trusted unless an unmodified checker accepted it and the bookkeeper agreed. Experiments
   may add ways to finish, never ways to skip.
2. Failures are written down as plainly as successes.
3. The owner's Mac does small compiles only. Heavy work runs here on the runners. Local leftovers are deleted.
4. Scenarios are fixed (`scenarios.json`, locked by hash). A changed definition is a new scenario id.
5. Messages to the owner: short, plain words, and mainly when the scoreboard changes.

## Scoreboard

| id | scenario | passes when | status | evidence |
|---|---|---|---|---|
| S1 | Forged proofs are refused | every damaged or dishonest split is rejected, with a reason | **pass** 7/7 | run 46866330243 (core) |
| S2 | Same answer as the normal check | split check of Lean core accepts exactly the 172,274 names the whole check accepts | **pass** | run 46866330243 |
| S3 | Same export by another route | per-module export agrees with stock lean4export on all 172,274 names | **pass** 0 differences | run 46866330243 |
| S4 | Riemann | all 54 chunks + join + the five statements match the challenge; no runner dies | 53/54 | runs 46873815377, 46892589960 |
| S5 | The Tengoku tree | every chunk of the tree + join accepted (what independent-check.yml is for) | running; 5/18 in the earlier attempt | run 46900973949 |
| S6 | The dense spot | Riemann declarations [1023524, 1025602) accepted on one runner, no swap | **fail** (>10 GB at 4 threads) | run 46892589960, chunk 34 |
| S7 | Never stuck | a run forced to stop every few minutes still finishes with the same table digest | not built | |
| S8 | From source to trusted | a named outside theorem goes tentative -> staging -> trusted through the real stages | not built; candidates `fermat_last_theorem`, `riemannHypothesis` | |
| S9 | Growth | runner-minutes per GB of export stay flat from core to Riemann to the tree | not measured | |

## In flight

- Run 46905064741: Riemann, chunk 34 only, with the one-thread retry and a 12 GB cap. Then join + compare.
- Run 46900973949: the tree as prepare / one runner per chunk / join.
- Background: a map of every place emissary and Tengoku drop, kill or leave out content (to define S8 and to
  aim the work at real stall points).

## Experiment log

| when (UTC) | what was tried | result |
|---|---|---|
| 12-02 10:45 | Split check on Lean core, 9 chunks | accepted, same 172,274 names; peak 0.48 GB against 0.99 GB whole |
| 12-02 11:05 | Per-module export of Lean core (2,356 modules) | 44 s, 0.45 GB peak; zero differences from stock |
| 12-02 11:05 | Fingerprints including bound-variable names | wrong: 17% of names differed between routes. Stock lean4export prints one expression for all that differ only in those names. Fingerprints now ignore them |
| 12-02 11:39 | Riemann probe, 5 of 54 chunks | all accepted; ingest of 61.5 GB in under 3 min |
| 12-02 11:41 | Tree: per-module export of 50,839 modules | 18-26 min, 1.04 GB peak. Then disk full (tables + exports) |
| 12-02 12:48 | Riemann, 8 shards of ~7 chunks | 47 chunks accepted; one runner shut down in chunk 34's retry and lost its 4 finished chunks |
| 12-02 13:31 | Tree, one runner, 18 chunks of 40M nodes | chunks 0-4 accepted; runner shut down in chunk 5's retry (no memory cap on that commit) |
| 12-02 13:30 | "Carry proofs two levels deep" as the retry for a refused chunk | works but wasteful: ~4 in 5 Riemann chunks need it, it doubles chunk size and caused both runner deaths |
| 12-02 13:45 | Theorems stating Acc/WellFounded always travel whole | did not reduce retries |
| 12-02 14:18 | Bisect chunk 4 down to one declaration | `GlobalTheory.Mem.VolFin.finVol`: refused with statements only and with proofs one level deep, accepted at two levels. Uses 117 theorems directly. Which of them it needs is not known |
| 12-02 14:34 | One runner per chunk, 10 GB cap, halving (Riemann) | 20 of 21 remaining chunks accepted. Chunk 34 failed cleanly: halving reached 2,078 declarations in a 143 MB piece and the kernel still passed 10 GB (7.87 GB resident when stopped) |

## What is understood

- Size is not the enemy. Slicing handles "too long". It does nothing for a small piece that is very hard to check.
- A kernel sometimes opens another theorem's proof. Rare per theorem, common per chunk.
- Kernel memory does not track chunk size (same-size chunks: 1.4 to 7 GB).
- A job whose `if` says `always()` cannot be cancelled. Results saved only at the end of a long job get lost.

## Next, in order

1. Chunk 34: read the one-thread result. If it passes, S4 can close. If not, find the declaration(s): memory per
   declaration inside [1023524, 1025602).
2. A "which proofs did you want" pass: a patched, untrusted copy of nanoda reports the theorems it tried to open;
   the chunk is re-cut with just those; the unmodified kernel does the check that counts. Replaces the wasteful retry.
3. Other independent kernels on the hard piece (the owner's `tmp-kernel-panel` builds ten at pinned commits).
4. Disk as extra memory for a single piece, then pause-and-resume across jobs for one that needs over six hours.
5. If a single declaration still does not fit: write down the kernel's steps and replay them (the owner's
   `warrant` kernel is the place to build that; the owner has said to build it if it solves the problem).
6. S7 (never stuck) and a deterministic table digest in `join`.
7. S8 from the stall map: where emissary's setup lost the 86 modules that lead to `fermat_last_theorem`.

## How to run things

- `poc/splitcheck/run.json` chooses what a push runs: `core`, `tree`, `rh` (`off`/`probe`/`full`), `diagnose_chunk`.
- `resume_run_id`: space-separated earlier runs whose accepted receipts are reused. `export_run_id`: the run
  holding the Riemann export artifact (46863276177, kept 7 days from 12-02).
- Each push starts its own run; runs do not cancel each other. A push that should run nothing sets all four off.
