# The drip: state of the work

A steady loop of experiments toward one goal. This file is the loop's memory: read it first, update it last.

**Ideas, designs, traps and measured laws are kept in `NOTEBOOK.md` (read it before building anything).**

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
| S4 | Riemann | all 54 chunks + join + the five statements match the challenge; no runner dies | **pass, with caveats** (`scoreboard/riemann/NOTES.md`): join accepted, 1,484,733 names, three standard axioms only, five statements match. A clean single run with the final tooling is still owed | run 46919160130 |
| S5 | The Tengoku tree | every chunk of the tree + join accepted (what independent-check.yml is for) | **pass**, now also as one clean run on one kernel version with the hints pass (36/36, same digest 0958fec6…). Still not a stand-in for the nightly check: it does not say which axioms each theorem uses | runs 46918645839, 46923436466 |
| S6 | The dense spot | Riemann declarations [1023524, 1025602) accepted on one runner, no swap | **pass**, retired into S10 (old kernel: one thread, 11.3 GB, 18 min; upstream kernel: 3.1 GB, 4 min) | runs 46905064741, 46913220703 |
| S10 | **Any shape, any size (the main measure)** | every case of the stress grid passes: 14 shapes of generated good libraries, 3-5 sizes each, source to verdict | **55 of 60 cases pass** (12-03 07:20). New overnight: **`haves 1000000`** (a million-step script, 49 min, with the script cut; without it the compile ran out its five hours), **`bigproof 1000000`** (163 min, compile on disk-as-memory), **`width 10000000`** (ten million theorems in 10,000 files, 172 min). **Fail**: `bigfile 10000000` (one file of ten million theorems: the compile used up its five hours). Under the relay: `compute 24` (8 h run, 47.7 GB frozen and growing; its last two thaws were refused), `spin 10000000` (10 h run so far), `modules 100000` (first 4.5-hour leg done). Not yet run: `bigproof 10000000` | runs 46918645839, 46921214883, 46923984135, 46927630783; `scoreboard/stress/` |
| S7 | Never stuck | a run forced to stop every few minutes still finishes with the same table digest | **first pass** (12-02 18:10): `spin 1000000` stopped every 30 s, frozen three times, carried over three machines of two processor kinds, finished with the same digest 425bd44e… as the uninterrupted run. One small case; not yet tried with real 5-hour legs, with disk as memory, or past the end of one workflow run | run 46935165424; `scoreboard/relay/` |
| S8 | From source to trusted | a named outside theorem goes tentative -> staging -> trusted through the real stages | not built; candidates `fermat_last_theorem`, `riemannHypothesis` | |
| S9 | Growth | runner-minutes per GB of export stay flat from core to Riemann to the tree | not measured | |

## In flight

(as of 12-03 08:22)
- Probe (run for f4cdd9b6): `Definitions.Def_WeierstrassCurve_DivPolyMulFormula` of Fermat, the module emissary's watchdog
  kept killing: total against own memory. About 4 h. If own memory is small, open the emissary pull request with the patch
  in `emissary-fix/` (both memory guards count own memory).
- Relay (run 46952714955): `compute 24`, `spin 10000000`; (run 46992826611): `modules 100000`, second 4.5-hour leg.
- To restart: the helper's work on one enormous term in bounded memory (lost in the session restart), and the cause of
  the 47-59 KB difference between the frugal front end's output and stock lean's on Fermat's files.
- Waiting on the owner: PR 1030 (review with a waiver line on head d8875ed0, then merge; branch is behind `main`).
- The drip: session cron `7,27,47 * * * *` + a background watcher on the relay runs + keep-awake.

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

| 12-02 14:55 | Riemann chunk 28 with halving and the 10 GB cap | accepted, 2,250 s; so 53/54 |
| 12-02 15:10 | Tree as prepare / one runner per chunk (36 chunks of 20M nodes) / join | export 25 min, tables packed and shared as an artifact; 30 chunks accepted in 3-9 min each, kernel peak up to 8.0 GB |
| 12-02 15:08 | Tree chunk 20 | failed, and not for memory: nanoda's stack overflowed ("fatal runtime error: stack overflow") after 24 s at 1.3 GB. My ladder called it "out of memory" and halved for nothing. Ladder now tells three endings apart: refused, stack, memory |
| 12-02 15:20 | Larger stack for nanoda at Tengoku's pin (3a24072, 22 Sep) | not possible: that commit hard-codes a 16 MB stack per checking thread. Upstream made it configurable on 29 Oct (79c9abe). Experiments move to upstream 7aa17cf (30 Nov), unmodified; scenarios file is now v2 and says so |
| 12-02 15:25 | flt-anthropic's last bump run (emissary 43828461425, 16 Nov), from its ledger | 48,460 theorems harvested; 25,267 passed Gate 2; 8,022 shipped. Held back at the root: 4,164 modules (16,391 theorems) "did not build in the tree" before the part was cut; 5,544 more modules cut only because they import one of those. `fermat_last_theorem` is not in the ledger at all: it never reached a Gate 2 verdict |
| 12-02 15:25 | Riemann chunk 34, old kernel, one declaration at a time | **accepted**: 18 min, 11.25 GB peak, 3.3 GB of the runner left. With four at a time it had passed the cap twice |
| 12-02 15:37 | The same chunk on upstream nanoda 7aa17cf | accepted in under 4 min at 3.06 GB. The newer kernel is far lighter here |
| 12-02 15:42 | Tree chunk 20 on upstream nanoda with a 256 MB stack | accepted (10 min, 4.3 GB): the stack overflow is gone |
| 12-02 15:29 | Riemann join with all 54 receipts | failed for a bookkeeping reason of mine: a chunk's failed attempts and its accepted one share file names across artifacts and one overwrote the other. Fixed: one gathering step takes accepted receipts only, and each receipt's header now carries a digest of its entries, which join checks |
| 12-02 15:40 | **Owner's correction**: success is not Riemann or Fermat passing; it is being robust to any good library of any shape or size | scoreboard re-centred on a stress grid (S10): `stress/gen.py` generates good libraries, big in one way each, from plain Lean source |
| 12-02 15:50 | First grid case tried with files cut into separate chunks: `unfold 4` (a check that makes the kernel open a chain of four other theorems' proofs) | **failed**. The retry carried proofs 2, then 4 levels deep; this needed 5, and the depth needed has no bound. A real hole, found in minutes by a generated case |
| 12-02 16:05 | The fix: a patched, untrusted copy of nanoda (`hints/patch_nanoda.py`) names every axiom whose value the kernel reached for and does not stop at the first refusal; the splitter carries exactly those theorems whole, and follows a hinted proof's head to the next theorem | `unfold 4` and `unfold 64` pass locally: one question, one name, one re-cut, and the unmodified kernel accepts |
| 12-02 15:55 | Riemann join and statement match (after two failures of my own plumbing) | **accepted**: 54 chunks, 1,484,733 names, table digest 622756aa…, axioms propext / Quot.sound / Classical.choice only; the five theorems match the challenge (0 differences). Summed kernel time 6.4 h; chunks total 111 GB for a 61.5 GB export. The record wrongly names the newer nanoda commit: these receipts were made with 3a24072. Noted in scoreboard/riemann/NOTES.md |
| 12-02 15:52 | Tree: last chunk (10) on upstream nanoda, then the join | chunk 10 accepted first try (79 s, 1.4 GB; it overflowed the old kernel's stack). **Join accepted**: 36 chunks, 1,903,201 names, digest 0958fec6…. The first complete independent check of the tree since 21 November |
| 12-02 15:56 | Stress grid, two smallest sizes of all 14 shapes (28 cases), source to verdict | 27 pass in 0.5-4.6 min each; `natlit 10000` did not start (my generator used a number conversion Python caps at 4,300 digits). All 28 jobs were marked failed by an artifact-name bug (a colon in a path); results recovered from the logs. Both fixed |
| 12-02 16:35 | Whole grid, 51 cases (written here as 55 at first: a miscount) | 44 of the 47 with a result pass, up to a million one-line theorems (14 min, nearly all of it compiling) and a million-digit number. Three stopped at compile for a generator fault (large declarations did not lift Lean's 200,000-heartbeat limit; fixed, rerun). **Three killed their runner within two minutes: `compute 22`, `compute 24`, `spin 10000000`, at the compile stage**: Lean's own kernel, running the computation inside `lake build`, used up the runner's memory. This is the dense spot, and it bites before my check stage is even reached |
| 12-02 16:45 | Compile under a memory limit, then again with disk as extra memory (swap) if that fails; the same for the check stage | built in the stress harness; running on the two computation shapes |
| 12-02 17:10 | `compute 20` with the cap and swap | **passes**: the first compile stopped at the 12 GB cap after 101 s; with 64 GB of disk as memory it compiled in 43 s, and the check ran at 5.1 GB. Total 4 min. Disk as memory turns a dead runner into a pass |
| 12-02 17:10 | `spin` up to 1,000,000 steps | passes, but it is not "little memory": the checker's memory grows with the steps (0.19, 0.7, 4.9 GB for 1e4, 1e5, 1e6). At 1e7 it will want about 50 GB |
| 12-02 17:20 | `deep 100000`, `modules 10000`, `bigproof 100000` | all pass. But the time is all in the compiler: `modules 10000` compiles for 72 min and checks in 19 s; `bigproof 100000` compiles for **61 min** and checks in 19 s (3,000 times less) |
| 12-02 17:20 | `bigproof 1000000` rerun | failed: the compiler took all the runner's memory after 11 min and the runner was shut down (that commit had no memory cap on the compile stage). At the rate seen at 100,000 it would also need days of compiling. So for one enormous proof the wall is Lean's compiler, in memory and in time, not the checker |
| 12-02 17:20 | Relay built (`relay.py`, job `relay`): any command and everything it started is frozen with CRIU (pinned v4.3.1, built from source), carried as an artifact with its working files, and thawed on the next runner; process numbers are kept high so the next machine has them free | first trial pushed (run 46932848956). Nothing known yet. Open risks: runners with different CPUs (a thaw is refused; the leg leaves the frozen job for another machine), runner image changes mid-run |
| 12-02 18:21 | `fanin 100000` rerun | **passes**: compile 121 min, check 33 s in 106 chunks at 0.17 GB. Again all the time is the compiler's |
| 12-02 18:38 | Relay on `compute 20` in 45-second legs (run 46938783106) | **pass, same table digest as the uninterrupted run** (1ee6c8ee…). Four legs on three processor kinds (EPYC 9V74 -> Xeon 8573C -> EPYC 9V45 -> 9V45); both crossings held (they fell in the compile). The job had made 64 GB of disk into memory on one machine; the next machines made it again before thawing. It was never frozen while actually holding pages on disk, so that is still untested. Largest frozen state 7.4 GB, frozen in 35 s |
| 12-02 18:40 | Disk arithmetic for one indivisible job on a free runner | about 89 GB of disk is free. Memory on disk (S) plus the frozen copy of the job (up to 16 + S) must fit there together, and again on the machine that thaws it. So the ceiling is roughly **45-50 GB of live memory for one indivisible job**, with S near 36 GB. `compute 24` needs several times that by its own growth (16 times `compute 20`): out of reach of this route on free runners unless the job itself can be cut |
| 12-02 18:42 | Relay on `compute 22` and `spin 10000000`, 2-hour legs, 36 GB of disk as memory (run for the next commit) | running |
| 12-02 19:10 | `compute 22` and `compute 24` with disk as memory (run 46927630783) | **both stopped at compile after 2.2-2.4 h, and the fault is my generator's**: `(kernel) deterministic timeout`. Lean's own kernel counts its work against `maxHeartbeats` (200,000 by default) and gives up, on any machine, however much memory it has. I had lifted that limit for the other large shapes but not for `compute` and `spin`. As written, these two libraries do not compile anywhere, so they were not good libraries. Fixed in the generator (`set_option maxHeartbeats 0 in`); the relay run I had started on the unfixed source (46946314558) is cancelled. `spin 10000000` in the old run is probably heading for the same end |
| 12-02 19:10 | PR 1030 on nanoda 7aa17cf, exempt list empty: the four shards holding the five theorems (runs 46943908072, 46943914189, 46943919307, 46943924097; main at 4278ae6) | **all four pass**: 152,152 / 173,310 / 139,707 / 143,309 declarations, no errors, nanoda 190-279 s, peak 2.0-6.9 GB (limit 10 GB), `exempt: 0 of the 0 listed`. Full 25-shard run started (46947854762) |
| 12-02 19:45 | **Owner's challenge**: I predicted that three of the four open cases would fail on free runners and was building nothing against it. Fair: I had named the missing answer ("cut the job itself") for hours and kept measuring instead | countermeasures, in order of how soon they land: (A) compile with Lean's own kernel off when the compile cannot fit; (B) compressed memory before disk and a compressed frozen state, to lift the ~50 GB ceiling; (C) cut one long kernel computation into many small lemmas made by an untrusted tool and checked one by one by the unmodified checker; (D) the same for one enormous proof term. What none of these reach: one declaration that is enormous for Lean's *elaborator* (the million-part proof) beyond the lifted ceiling |
| 12-02 19:50 | (A) Compile with `debug.skipKernelTC` as the second rung of the compile ladder | on `compute 16` locally: 4.3 s and 0.88 GB become 0.25 s and 0.43 GB. The computation that blew up inside the compiler is then run only by the independent checker. The result records `lean_kernel_skipped` (one kernel's word, not two, for that library). Relay relaunched with it on `compute 22`, `spin 10000000` and `compute 24` (run for b413624); the earlier relay run 46949595919 cancelled |
| 12-02 20:30 | Fermat's largest source files, read from the public repository | not one giant proof: 570-1,240 small machine-written lemmas per file (median 9-14 lines), every file importing all of Mathlib, work limit raised 20-fold. Today's real "too big to build" is a long file, not a long declaration |
| 12-02 21:30 | **Frugal front end** (`frugal/`): one file compiled in segments, each a fresh process, state carried as a chain of small files with Lean's own experimental state saver | on 20,000 one-line theorems: stock lean 1.84 GB in one process; frugal five processes of 0.52-0.90 GB; **compiled module byte-identical to stock lean's**. Details and traps in NOTEBOOK.md. Runner job `frugal` started on one file of 1e5, 1e6 and 1e7 theorems (run for the next commit) |
| 12-02 20:16 | PR 1030 on nanoda 7aa17cf, exempt list empty: the whole check (run 46947854762, main at 4278ae6) | **passes**: plan, 25 shards, report; nanoda 7aa17cf, 0 errors, 4,829,584 declarations checked, `exempt: []`, axiom scan passed; shards 12-32 min. **Opened competemath/tengoku#1049** into 1030's branch (two commits; never merged by me); trial branch deleted. Needs the second code owner (`mikaelbashir14096545`): every changed file but `docs/testing.md` is under `.github/` or `scripts/ci/` |
| 12-02 20:22 | `haves` (one flat tactic script of N steps, each using the one before): 1e3, 1e4, 1e5, 1e6 | 1e3 and 1e4 pass (compile 2.2 s and 30 s). **1e5 and 1e6 killed their runners within ten minutes**: the compile ladder's last rung (disk as memory) had no limit; my fault, fixed (limit = memory + disk added). So one tactic script of 100,000 short steps, about 5 MB of source, already does not compile in 16 GB. This is the single-declaration gap, and it is much closer than `bigproof` suggested |
| 12-02 20:22 | `frugal` job, first try | all three died in my own script (the step ran with `-e`; stock lean failing under the limit ended the step). Stock lean did fail at 100,000 one-line theorems under a 14 GB address-space limit; replaced by a real memory limit (cgroup, 14 GB, no swap). Rerun |
| 12-02 21:50 | **Correction of my own finding**: "one big term compiles superlinearly, 61 min at 100,000 parts" | mostly wrong. 32 of 39 s at 10,000 parts is Lake asking `lean` for an editor index (`-i`), which rescans one long line per reference; found by the research helper, checked by me (7.4 s without, 38.9 s with, same compiled module). The harness now compiles through a wrapper that skips the index. `bigproof` and `fanin` large sizes rerun (run for the next commit). What stays true: about 38 KB of memory per part, so 1e6 parts needs about 40 GB |
| 12-02 21:50 | Cutting inside one declaration: helper's prototype (`cut-prototype/`) | term cut, tactic cut and statement cut all work at 1e4 with failures always as errors; flat `have` chains are the truly quadratic case (2.1 GB at 8,000 steps) and need hypothesis pruning at each cut. Details in NOTEBOOK.md |
| 12-02 21:00 | `compute 22` under the relay harness with the kernel-off compile rung (run 46952714955) | **passes in 47 min, in one leg**: compile first try stopped at the 12 GB limit (24 s); with Lean's kernel off the compile takes 0.4 s; the check fails under the 12 GB limit (37 min in the ladder) and passes with 36 GB of disk as memory in 9 min. My estimate had been 4-14 h with a 50-60% chance |
| 12-02 21:00 | Reruns compiled without the editor index (run 46965585231) | `bigproof 100000`: compile 133 s (was 3,672 s), whole case 3 min. `fanin 100000`: 6.5 min (was 121 min of compile), though its compile needs the disk-as-memory rung. `deep 100000`: 81 s. `haves 100000`: fails at compile at every rung, now without killing the runner |
| 12-02 21:00 | Frugal front end on a runner, one file of 100,000 theorems (run 46962827575) | stock lean: 3 min 23 s at 7.66 GB. Frugal: 3 min 19 s in two processes, **compiled module identical bytes to stock lean's**. But peak 6.3 GB: it paused only when it held 3 GB (after 97,407 commands) and writing the state then doubled it. Lesson: pause at well under half the memory one means to stay under; and the links are fat (1.06 GB for 97,407 declarations) |
| 12-02 21:00 | competemath/tengoku#1049 | its own CI: 16 checks pass, none failing, none pending |
| 12-02 21:40 | Frugal front end as a drop-in for Lake: it now takes `lean`'s own command line (`-o -i -c --setup -D`), reads Lake's setup file, writes the module, an empty editor index and the C file | a four-module project built through Lake with it in place of `lean` (`LAKE_OVERRIDE_LEAN`, a wrapper that starts it again while it exits with 75): **all four compiled modules byte-identical to a stock build**, peak 0.77 GB against 1.83 GB, 30 s against 33 s. Now the harness's first compile rung (then: kernel off; stock lean; disk as memory), with limits on memory really used (a cgroup) instead of address space. Broad rerun started (all shapes at their three smallest sizes plus the large named cases) |
| 12-02 21:35 | Broad rerun with the frugal front end as the compile route (run 46970437527) | 48 of the 49 finished cases pass, **all 48 compiled by the frugal front end** (no regression); the one failure is `haves 100000`, at every rung. Five long cases still running |
| 12-02 21:55 | **Why a long flat tactic script needs quadratic memory, and a fix.** Lean's runner of a tactic sequence (`evalSepTactics`, Elab/Tactic/BuiltinTactic.lean) recurses once per step, and each level keeps `mkNullNode stx.getArgs[1...*]`, a copy of the rest of the script, for the editor's incremental reuse, until the script ends | the frugal front end now registers a plain loop in front of Lean's elaborators for the three kinds of tactic sequence (`seqLoop`, `installPlainSequences`; the elaborator is untrusted, the kernels check the result). Local, `haves`: 2,000 / 4,000 / 8,000 / 16,000 steps take 0.47 / 0.52 / 0.64 / 0.86 GB (was 0.56 / 0.85 / 1.76 GB at the first three); **compiled modules byte-identical**. Time still grows fast (4.6 s, 11.6 s, 55 s at 4,000 / 8,000 / 16,000). `haves 100000` and `1000000` sent to the runners |
| 12-02 22:05 | Regression pass with the plain-loop fix (run 46976257254) | 33 of 33 finished cases pass, all compiled by the frugal front end; `haves 10000` compiles in 13 s (was 25-30 s). `haves 100000` and `1000000` still compiling |
| 12-02 22:05 | Frugal on one file of 1,000,000 theorems (run 46962827575) | **finishes: 82 min; stock lean did not finish in 60 min under 14 GB.** But: 1,034 restarts, because the budget counted the mapped state links as memory and paused after every 384 commands; links 12.6 GB in all (12.6 KB a declaration against 0.92 KB in the compiled module); the last process, which writes the 924 MB module, peaked at 9.9 GB (it reads every link), and one resume at 12.8 GB. So memory is not yet bounded at this size, though most of it is mapped files the system may drop. Budget now counts the process's own memory only (`RssAnon`); measurements split own memory from mapped files. Rerun started |
| 12-02 22:05 | Probe of two of Fermat's largest files, built from source with their dependencies (run 46954700941; 2.2 h, 7,605 compiler processes: Mathlib was compiled, the published cache was not used) | **every module that does `import Mathlib` shows 7.1-7.6 GB before its first declaration** (4-second definition files peak at 7.1 GB). The 12,013-line file climbs steadily from 7.1 to 9.7 GB over 120 s; the 13,174-line one from 7.6 to 8.4 GB over 70 s. No swap used. So today's wall is (a) what importing Mathlib costs, times the number of compilers run side by side, and (b) a steady climb with the file's length. How much of the 7.1 GB is mapped files (droppable) and how much is the process's own was not measured; the probe now splits them and tries the same files through the frugal front end built with the project's Lean 4.33.1. Rerun started |
| 12-02 22:05 | Relay, 2-hour legs: `compute 24` and `spin 10000000` (run 46952714955) | both frozen at the end of leg 1, **while holding 11.5 and 12.5 GB on disk-as-memory** (27.4 and 28.4 GB frozen, 10 min to freeze): the first freezes of a job that is using swap. Both are in the kernel check, so they wait for a runner of the same processor kind (EPYC 9V74, EPYC 7763) |
| 12-02 22:05 | The old relay run of `bigproof 1000000` (46938783106) | cancelled: it was compiling with the editor index (hopeless); the case runs in 46970437527 with the new compile route |
| 12-02 22:40 | `haves 100000` with the plain-loop fix (run 46976257254) | **passes**: compile 2,052 s on the first rung (frugal front end, Lean's kernel on, 12 GB limit), check 26 s at 0.21 GB. Before the fix it failed at every rung. Time is quadratic (16,000 steps 55 s, 100,000 steps 34 min), so 1,000,000 steps is about 57 h and about 27 GB: that size needs the script itself cut into segments |
| 12-02 22:40 | `modules 10000` through the frugal front end (run 46970437527) | passes; compile 80 min, as with stock lean: the time is Lake's, per module |
| 12-02 23:15 | `bigfile 1000000` as a whole stress case (run 46970437527, the frugal version before the budget fix) | **passes in 108 min**: 13 chunks accepted, checker 51 s at 0.26 GB. The first compile rung (frugal, kernel on, 12 GB group) failed after 101 min, near the end; the second rung (kernel off) picked up the state links the first had left and finished in 6 min. So the result is flagged `lean_kernel_skipped` although only the tail was compiled that way: the flag errs on the cautious side |
| 12-02 23:15 | Frugal on 1e6 theorems again, budget counting only its own memory (run 46981781255) | 9 processes instead of 1,034; 36 min instead of 82; links 10.9 GB. Its own memory still peaks at 7.2 GB (writing the state, and at the end the 924 MB module): fine for 1e6, not bounded for 1e7. Stock lean again did not finish in 60 min |
| 12-02 23:15 | Relay: `compute 24` and `spin 10000000`, thaw of a job frozen while using disk as memory (run 46952714955) | **both thawed** on a runner of the same processor kind (after 6 and 1 short legs on other kinds) and have been running their second 2-hour leg for over 80 min. Frozen states travelled as 10.9 and 11.1 GB artifacts |
| 12-02 23:55 | **The script cut is built into the frugal front end** (a research helper built it to my design; I checked and hardened it) | a long tactic script is cut every 2,000 steps into separate lemmas, each proved from a pruned context, in a fresh process if need be; in the written module every piece is a theorem and `#print axioms` reports none. Local: 32,000 steps in 20 s (uncut: over 3 min), time linear at 0.6 ms a step. 17 robustness cases pass (failing pieces fall back to compiling the declaration whole). What is left is parsing the declaration at once (~14 KB a step). `haves 100000` and `1000000` sent to the runners with it, plus a regression pass |
| 12-03 00:00 | The script cut on runners (run 46995050547) | `haves 100000`: **compile 113 s (was 2,052 s with the plain loop alone), and the independent checker accepted every chunk**, so the cut's output (the theorem plus its `_cut_k` lemmas) goes through the whole pipeline. Regression: 34 of 34 finished cases pass, all compiled by the frugal front end. `haves 1000000` with the cut is running |
| 12-03 00:00 | Next piece handed to the helper | one enormous *term* in bounded memory (scoped elaboration of large sub-terms, proofs turned into auxiliary theorems, statement pieces spliced), plus a design note for streaming a tactic block so the whole declaration is never parsed at once |
| 12-03 00:26 | `haves 1000000` with the script cut (run 46995050547) | **passes in 49 min**: the first three compile rungs fail in about 40 s each (reading the declaration needs more than the 12 GB group), the disk-as-memory rung compiles it in 46 min, the checker accepts 11 chunks in 31 s. The same case without the cut (run 46976257254) used up its five hours and failed |
| 12-03 00:01 | `bigproof 1000000` (run 46970437527, frugal before the script cut, no term cut) | **passes in 163 min**: compile on the disk-as-memory rung 158 min, check 80 s at 0.95 GB. Memory is not bounded (about 38 KB a part); it got through on swap |
| 12-03 00:09 | `width 10000000` (run 46970437527) | **passes in 172 min**: 10,000 files of 1,000 theorems, compile 159 min, 92 chunks accepted |
| 12-03 02:16 | `bigfile 10000000` (run 46970437527, frugal before the budget fix) | **fails**: the compile used up its five hours. Expected to stay out of reach: about 110 GB of state links against 89 GB of disk, and the last process must hold the whole module |
| 12-03 07:20 | Relay, `compute 24` (run 46952714955) | four 2-hour legs done, each frozen and thawed on the same processor name: frozen state 27.4 -> 32.5 -> 34.9 -> 47.7 GB (32 GB of it on disk of 36). Then **two thaws refused on machines with the same processor name** ("CPU xfeatures has unsupported bits (0xe0)"): the same model name does not mean the same features. A third such refusal will mark it lost, wrongly; and it is 4 GB from the memory ceiling in any case. Fix for the tool: compare the feature lists, not the name |
| 12-03 07:20 | Relay, `spin 10000000` | five legs done (10 h of running), frozen state 23-33 GB; one thaw failed ("Can't open vma") and the next attempt worked. Still going |
| 12-03 07:20 | Relay, `modules 100000` (run 46992826611) | first 4.5-hour leg done, frozen in 0.3 s at 0.7 GB; second leg running |
| 12-03 01:55 | Fermat's two largest files again, own memory split from mapped files (run 46981781255) | **of the 7.1-7.5 GB each compiler shows after `import Mathlib`, about 0.5 GB is its own; about 7 GB is Mathlib's compiled files mapped in**, which the system shares between compilers and can drop. The two big files peak at 2.75 and 1.35 GB of their own memory. So these files are not memory-hungry: a rule that kills a compile on its total resident size is counting the mapped library |
| 12-03 01:55 | The same two files through the frugal front end, built with the project's Lean 4.33.1 | it builds and compiles both (own memory 1.68 and 0.72 GB against 2.75 and 1.35 GB for stock lean, similar time). **But the compiled modules are not identical to stock lean's**: 59 KB and 47 KB smaller (68.87 vs 68.93 MB; 13.98 vs 14.03 MB). Cause not yet known; first suspect is the linter record stock lean adds to the module before writing it. "Byte-identical" holds for every core-only test, not for these |
| 12-03 07:20 | Session restart | the scratch directory with my working copy, the Rust tools and the helper's unfinished term-cut work was cleared; the session folder and the branch are intact and agree. The helper's term-cut task has to be started again |
| 12-03 07:28 | competemath/tengoku#1049 | **approved** by the second code owner (`mikaelbashir14096545`); 16 checks green, merges cleanly into PR 1030's branch. Merging is the owner's (I never merge). After that: PR 1030's own description needs the new wording, 1030 needs its own review and merge, then the first nightly on `main` with the new checker is the last step of the migration |
| 12-03 07:35 | **Emissary's memory watchdog counts the mapped library** (read in `scripts/setup-source.mjs`, "memory watchdog": Linux `VmRSS + VmSwap`, limit `EMISSARY_FOOTPRINT_MB` = 10,240 MB) | with `import Mathlib` about 6.5-7 GB of every compiler's VmRSS is Mathlib's compiled files, mapped and shared; a Fermat file that needs 3 GB of its own shows 10 GB and is killed, and its importers are left out. Fix to prepare: count own memory (`RssAnon + VmSwap`). To confirm on the modules that were actually killed |
| 12-03 07:50 | PR 1049 merged by the owner (07:30, merge d8875ed0 into PR 1030's branch); PR 1030's description updated by me at the owner's word | new checker, stack as configuration, empty exempt list, the full run 46947854762 and a new suggested waiver reason are in it. PR 1030 itself: no review yet, `campaign-gate` red until a waiver review on head d8875ed0, and the branch is behind `main` |
| 12-03 07:50 | The drip, after the owner found nothing running | the self-rescheduled wake-up died with the session restart. Now: a fixed schedule (session cron `7,27,47 * * * *`), a keep-awake request, and a background watcher on the relay runs so the hold stays active. Still session-bound: quitting the app ends it; only a cloud schedule would survive that |
| 12-03 07:50 | Emissary's watchdog, read in full (`scripts/setup-source.mjs`, `footprintsMB`) | Linux: `VmRSS + VmSwap` per process against 10,240 MB (14 GB alone). Its own history fits the miscount: "every closure process ... was killed at 10.3-11.8 GB under the 10 GB limit, 62 of 64 shards ... exported nothing" (flt-anthropic, 3-4 Nov), and such a process maps most of the library's compiled files. The machine-wide guard already uses MemAvailable, which does not count mapped files twice. Fix being prepared: per-process measure = own memory (`RssAnon + VmSwap`) |
| 12-03 08:00 | Fix for both of emissary's memory guards, written and tested locally (`emissary-fix/0001-memory-guards-count-own-memory.patch`; branch `fix/memory-guards-count-own-memory`, not pushed) | `setup-source.mjs` (`footprintsMB`) and `scripts/bump/gate2_guard.py` (`footprint_from_status`, `rss_kb`) now count `RssAnon + VmSwap` (VmRSS only where RssAnon is not reported). Gate 2's guard had the same miscount: it summed resident memory of the Lean process group against 80% of the machine. Tests: `test_big_memory_bump.py` 34 run (the 2 errors are a missing `yaml` module on my Mac, the same before the change), `test-setup-memory.mjs` 48 ok. Held back until a runner measurement of a module the watchdog really killed: `Definitions.Def_WeierstrassCurve_DivPolyMulFormula` ("killed at 11 GB in 5 of the first 17 chunks of every round", 2,896 modules behind it); probe started (run for the next commit, about 4 h because Mathlib is compiled from source) |
| 12-03 08:10 | Relay tool fixed for the next runs (`same_kind` in `relay.py`) | a machine is the same kind only if the processor name matches AND it has every feature the freezing machine had; six refusals on such a machine before a job is called lost (was three). The two relay cases in flight still run the old code: `compute 24` has had three thaws refused (8 h run), `spin 10000000` two (10 h run); either may be called lost wrongly |
| 12-03 08:22 | **Why the saved state is twelve times the compiled module**, measured field by field (`unsafeCast` to a structure of the same shape) | Lean keeps, for every declaration, a private snapshot of the whole environment as it stood just after it (`Environment.localRealizationCtxMap`, for deriving helper constants later). Each has its own array of every extension's state: about 8 KB a declaration. Of 9.2 KB of state per one-line theorem the kernel's part is 0.9 KB and the extensions' 0.6 KB |
| 12-03 08:22 | The frugal front end drops the snapshots of *theorems* (`dropTheoremSnapshots`; definitions and types keep theirs; Lean's own fallback computes cached values in the current environment when a snapshot is missing; asking to realize a constant for a theorem would be a loud error) | 8,000 theorems, first state link after 4,000: 65.9 MB -> 40.9 MB (per declaration 9.3 KB -> 3.0 KB); compiled module the same with and without. For ten million theorems that is about 30 GB of links instead of 110 GB: fits a runner's disk. `FRUGAL_KEEP_SNAPSHOTS=1` turns it off |
| 12-03 08:22 | **Correction: "byte-identical to stock lean" was only true of theorem-only files.** On files with definitions or tactic proofs the frugal output differs from stock lean's by a few bytes (9 small shapes: 2 identical, 7 not) | cause found: it is **Lean's own parallel elaboration**. Stock `lean -DElab.async=false` differs from stock `lean` in the same way, and the frugal output is byte-identical to stock `lean -DElab.async=false` on the three shapes compared (haves, spin, natlit). Probably also the 47-59 KB on Fermat's files; to confirm there. What exactly differs between Lean's two modes, and whether it can matter to an importer, is with the helper |
| 12-03 08:22 | Launched | regression pass with the pruning; `bigfile 1000000` in the `frugal` job; `bigfile 10000000` under the relay with the frugal front end (4.5-hour legs) |
| 12-03 08:36 | Regression pass with the snapshot pruning (run 47065931640) | 35 of 35 pass, all compiled by ['frugal']; haves 100000 compile 144.9 s; bigfile 100000 compile 152.8 s |
| 12-03 08:36 | Compressed memory in RAM (zram) instead of disk-as-memory, in the harness (`add_zram`, `SWAP_KIND=zram`, 96 GB of uncompressed room; the result records how much went in and what it took) | launched on `compute 20`, `compute 22`, `compute 24`, `spin 10000000` as plain stress cases (run for 9058c77b). Unknowns: whether the runners' kernel has the module, and how well a checker's heap compresses |
| 12-03 08:45 | `compute 20` in the compressed-memory run (47067984748) | passes in 2.5 min on the first compile rung with Lean's kernel on (the limit on memory really used lets it through where the address-space limit did not); compressed memory was not needed, so nothing learnt about it yet |
| 12-03 09:05 | **Lean's own kernel as a pass of its own** (`second_kernel` in `stress/run_case.py`: `lake env leanchecker <modules>` after the join, for a library compiled with the kernel off; recorded as `lean_kernel`: accepted / refused / no verdict; never a reason for the case to fail) | local: a library compiled with the kernel off is accepted (1.9 s); the same with `theorem bad : 1 = 2 := by decide +kernel` added compiles with the kernel off (which is exactly the risk of that rung) and is **refused** by the separate pass, with Lean's kernel error. On runners: `haves 1000000` and `bigproof 1000000`, both of which compile with the kernel off (run for the next commit; also the first compiles that will lean on compressed memory) |
| 12-02 17:22 | Relay trial 1 (run 46932848956) | **freeze works**: a compile in progress (7 processes, 1.7 GB) frozen in 0.4 s; the whole state travels as a 99 MB artifact. The thaw legs never got that far: my setup asked for a package name Ubuntu 26.04 does not have. Fixed |
| 12-02 17:40 | Relay trial 2 (run 46933255755) | freeze again fine (4 processes, 6.0 GB, 20 s). **Every thaw refused, because runners have different processors**: frozen on an Intel Xeon 8573C; an AMD EPYC 9V74 refused it ("xsave size mismatch": the saved processor state is laid out differently) and an AMD EPYC 7763 refused it (no AVX-512 at all). Four processor kinds seen in two trials (also EPYC 9V45). My rule "three refusals = lost" then gave the job up, wrongly: a refusal by another kind of machine says nothing about the job |
| 12-02 17:45 | Relay trial 3 (run 46934384019): job started processor-neutral (C library and bookkeeper told not to use AVX-512); a leg on another processor tries the thaw without CRIU's processor check | **a job frozen on one processor was carried on by another**: frozen on an Intel Xeon 6973P-C (a fifth kind), thawed on an AMD EPYC 7763 in 2.9 s. **Then it died there**: 30 s later the next freeze found one process writing a core dump (state "I", CRIU gave up after 10 s), and soon after every process of the job was gone without a result. My reading, not proven: the C library had picked, on the Intel machine, routines the AMD one cannot run (the RTM variants; only AVX-512 was masked). My tool then called the job lost although the frozen state from before was still good |
| 12-02 18:00 | Relay trial 4 (run for eb51b20) | crossing is now fenced: more code paths masked at the start (RTM, AMX, ...); the job says when it may cross (compile and export yes, the kernel check never, so the trusted stage always stays on one kind of processor); a crossing that is refused, dies or ends in failure is rolled back to the frozen job and that processor kind is not tried again; each leg records which processor features the freezing machine had and this one lacks. Running, 30 legs |
| 12-02 18:10 | Relay trial 4, result (run 46935165424) | **pass, same table digest as the uninterrupted run** (425bd44e…). Leg 1: Intel Xeon 8573C, frozen mid-compile (5.4 GB, 21 s to freeze). Leg 2: AMD EPYC 9V74 carried it on (thaw 2.2 s; this crossing held), compile and export finished, frozen at the start of the check. Two EPYC 7763 legs correctly left it alone (the check does not change processor kind); each cost under a minute. Legs 3 and 4: EPYC 9V74 again, frozen once more mid-check (4.1 GB), then finished: join accepted. The features the Intel machine had and the AMD one lacked include `rtm` and `hle`, which fits the reading of trial 3's crash |
| 12-02 17:20 | The five theorems that tengoku PR 1030 exempts because the old nanoda never finishes them | in the clean tree run (46923436466) upstream nanoda 7aa17cf **checked all five as theorems**, in accepted chunks: chunk 10 (two of them; 80 s, 1.4 GB), chunk 24 (77 s, 2.4 GB), chunk 29 (Navier-Stokes; 191 s, 2.8 GB), chunk 32 (`PDT.Mahler.boxD4_all`; 122 s, 6.4 GB). Seen in the split route only; not yet on a whole export |

## What is understood

- Size is not the enemy. Slicing handles "too long". It does nothing for a small piece that is very hard to check.
- A kernel sometimes opens another theorem's proof. Rare per theorem, common per chunk.
- Kernel memory does not track chunk size (same-size chunks: 1.4 to 7 GB).
- A job whose `if` says `always()` cannot be cancelled. Results saved only at the end of a long job get lost.
- A kernel run can end without a verdict in three different ways (it says no; its stack overflows on deep terms; it
  is stopped for memory). Each needs its own remedy, and mistaking one for another wastes hours.

## Where the real pipeline loses good content (from reading both repos, 12-02)

Ranked, most severe first. Full notes are in the session that produced this; the short form:

1. **Emissary setup, closure and export per module**: each process imports the union of its batch, so a module near
   the top imports the whole library plus Mathlib. flt-anthropic: 62 of 64 shards exported nothing; 63 of 86 top
   modules ended "no closure". A failed module is final and the library still counts as set up.
2. **One memory-killed module takes every importer with it**, at three places: the source build ("toobig", 14 GB;
   4 flt modules became 86, the final theorem among them), Gate 2's killed list, and the tree build (PrimeGaps186).
3. **Gate 2's time budget**: no verdict means the module and its importers are cut (navier-stokes-euler: 1,223
   modules, 12.7k theorems). Deferred targets have no scheduled follow-up.
4. **Whole-tree single-process steps with fixed caps**: the independent-check export (the nightly cancellations),
   the union import and axiom scans in verify and in the merge queue, `lake build Tengoku.All` in 35 minutes.
5. **Libraries of individually heavy modules never finish their build rounds** (finite-simple-groups-lean: 10-12 GB
   and ~110 s a module; 95 built per 5-hour round; ~41 more rounds needed against a ceiling of 18).
6. Serial parts against a 72-hour window; one-shot pickups that never retry; artifacts that expire in 3 days in the
   middle of a chain; drops that leave no reason behind.

What this means for the design: (a) no step may load a whole library or the whole tree in one process;
(b) a unit that cannot be done now must never take its importers with it or be dropped for good: it stays pending
with a next step; (c) progress has to outlive any one job and any artifact's lifetime.

## Design, as it now stands

Every way of being big needs its own answer, and the last one must work for anything:

| what is big | answer | state |
|---|---|---|
| the number of declarations | chunks with statements-only interfaces | built |
| the number of files, the import fan-in | one export per module, nothing imported | built |
| a check that opens other theorems' proofs | ask an untrusted copy of the kernel what it reached for; carry exactly that; repeat until it stops asking | built, first grid cases pass |
| nesting depth of one term | larger kernel stack (256 MB, 1 GB, 8 GB on one thread) | built |
| memory of several heavy checks at once | one declaration at a time | built |
| a chunk that still does not fit | cut it in two, down to one declaration | built |
| **one proof too large for a runner** | cut the proof itself into lemmas (any proof of the same statement will do) | not built |
| **one computation too long or too big for one job** | disk as memory (built in the stress harness; `compute 20` passes with it); freeze the running job and thaw it on the next runner (`relay.py`, built, first trial running) | partly built |
| the same two at compile time | the same relay: it freezes whatever is running, compiler included. Compile time is now the measured wall for one enormous proof (61 min at 100,000 leaves) | first trial running |

## Next, in order

(as of 12-02 17:25)
1. Relay: make the trial pass at every stage (compile, export, check), then give it real legs (5 h) and put it under
   `compute 24`, `spin 10000000` and `bigproof 1000000`. Then S7 is the relay trial itself with a digest comparison.
2. Disk as memory as a rung of `pipeline.py`'s own ladder (today it lives in the stress harness only).
3. Per-theorem axioms in the join; one clean Riemann run; the compile stage of real libraries (S8).

(as of 12-02 16:00)
1. Read the larger grid sizes. Each shape's first failing size says which unbuilt answer is needed first.
2. Per-theorem axioms in the join (what `axiom_scan.py` gives), so the split route can stand in for the nightly check.
3. One clean Riemann run with the final tooling, for a record without caveats.
4. The two unbuilt answers: cutting one proof into lemmas; pausing and resuming one computation across jobs.
5. The compile stage (from source), where flt-anthropic actually loses most of its theorems.

Older list, kept for the record:


0. Tree chunk 20 and the five stragglers: resumed with the larger-stack rung (reads the tables of run 46900973949).
1. Chunk 34: read the one-thread result. If it passes, S4 can close. If not, find the declaration(s): memory per
   declaration inside [1023524, 1025602).
2. A "which proofs did you want" pass: a patched, untrusted copy of nanoda reports the theorems it tried to open;
   the chunk is re-cut with just those; the unmodified kernel does the check that counts. Replaces the wasteful retry.
3. Other independent kernels on the hard piece (the owner's `tmp-kernel-panel` builds ten at pinned commits).
4. Disk as extra memory for a single piece, then pause-and-resume across jobs for one that needs over six hours.
5. If a single declaration still does not fit: write down the kernel's steps and replay them (the owner's
   `warrant` kernel is the place to build that; the owner has said to build it if it solves the problem).
6. S7 (never stuck) and a deterministic table digest in `join`.
7. S8: find exactly where `fermat_last_theorem` (upstream module `Theorems.Thm_fermat_last_theorem`) stopped: the
   source build, the export, Gate 2, the bundle or the tree. Then replace emissary's import-everything closure and
   export with per-module reading (stall point 1).

## Side track: moving the tree's second checker to upstream nanoda

Owner's instruction (12-02): go ahead, in parallel, **only when it does not hinder the main objective**. It touches
nanoda only (the independent second checker of `independent-check.yml`, read at release time); Lean's own kernel and
what is already trusted are not affected.

Change: `NANODA_COMMIT` 3a24072 -> 7aa17cf in `independent-check.yml` (the only pin in the tree), plus
`"stack_size_bytes": 268435456` in that workflow's nanoda config, plus a line in `docs/testing.md`.

| step | state |
|---|---|
| 1. Whole tree on the new version alone; digest must equal 0958fec6…7c55 | **pass** (run 46923436466): 36/36 chunks, 1,903,201 names, digest identical |
| 2. Damaged-proof tests with the new version | pass, 7 of 7 refused (12-02, on Init) |
| 3. The nightly's exact config plus the stack line, on the empty export and on Init | pass: exit 0, and the report step's pattern `Checked N declarations with no errors` still matches |
| 4. The two-line change in `competemath/tengoku-sandbox`, one run there | **pass** (run 46928914638): 794,212 declarations checked with no errors in 11 min 52 s, 8.9 GB peak; the report step and the axiom scan passed |
| 5. One tooling pull request to `main` (never merged by me) | **owner's answer (12-02 18:15): "do what you think is best, ensuring the change is guaranteed to be seamless ... lmk if anything needs approving by the second code owner account"**. Plan: a branch on top of PR 1030 (pin, stack as a config line, the progress thread re-made for 7aa17cf; a second commit that empties the exempt list, kept only if a runner trial passes without it), trialled before it is proposed. Earlier note: the owner's open PR 1030 (`feat/independent-check-shards`, 21 Nov) rewrites the same workflow and carries `scripts/ci/nanoda.patch` (1 GiB stack + a progress thread) written against the old pin. That patch does not apply to 7aa17cf, where the stack is a config line and the five exempt theorems check without help. Bumping `main` alone would conflict with 1030; the bump may belong inside 1030 |
| 5b. Done instead: competemath/tengoku#1049 into PR 1030's branch, after a passing 25-shard run with no exemptions | open, waiting for review |
| 6. Watch the next nightly | after 1030 and 1049 are merged by the owner. Note: the nightly stalls in its export step before nanoda runs, so the bump shows no benefit until that step is replaced |

Not in scope unless asked: the pins in `tmp-kernel-panel`, `warrant`'s differential test and `tmp-sentinel`.

## How to run things

- `poc/splitcheck/run.json` chooses what a push runs: `core`, `tree`, `rh` (`off`/`probe`/`full`), `diagnose_chunk`.
- `tree_tables_run_id`: reuse that run's packed tables instead of fetching and exporting the tree again (kept 2
  days); `tree_resume_run_id`: space-separated runs whose accepted tree receipts are reused.
- `resume_run_id`: space-separated earlier runs whose accepted receipts are reused. `export_run_id`: the run
  holding the Riemann export artifact (46863276177, kept 7 days from 12-02).
- Each push starts its own run; runs do not cancel each other. A push that should run nothing sets all four off.
