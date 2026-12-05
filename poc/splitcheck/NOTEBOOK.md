# Notebook: what has been learned and designed, so it is not lost

Written 2026-12-02, 20:00 UTC, at the owner's request, before the investigation of the last gap (section 9).
`DRIP.md` is the running log (scoreboard, what ran when). This file is the memory of *ideas*: why each mechanism
exists, the traps already stepped in, the measured laws, and the designs that are decided but not built, in enough
detail to build them later without rediscovering anything. Keep it current when an idea changes.

## 1. The goal, in one paragraph

An intake pipeline for competemath/tengoku + emissary-archangel (theorems going tentative -> staging -> trusted)
that **always eventually** processes and trusts outside Lean content that is safe and good, **whatever its shape or
size**, on free GitHub runners (4 CPUs, 16 GB RAM, about 89 GB free disk in practice though only 14 GB is promised,
6 hours a job, at least five different processor kinds). Passing Riemann or Fermat is not the goal; surviving any
good library is. Nothing may depend on the authors' cooperation. Honest results only.

## 2. Who is trusted

| part | trusted? | why |
|---|---|---|
| the checker (nanoda, unmodified, pinned 7aa17cf) | yes | its "accepted" is the verdict |
| Lean's own kernel | yes, as a second opinion | to run as its own pass (section 6, layer 1b) |
| `bookkeeper` (receipts, join, compare) | yes | small Rust program; adds the chunks up |
| artifact storage between jobs | yes, already | receipts sit there; so may frozen jobs |
| splitter, exporter, hints pass, relay, compiler/elaborator, any proof-cutting tool | **no** | whatever they produce is checked afterwards; a mistake can only cause a refusal |

Consequence used everywhere: **anything untrusted may be replaced, patched, parallelised or approximated freely.**
The elaborator (the part of Lean that turns source text into terms) is untrusted. This is the key to section 9.

## 3. The pipeline as built, stage by stage, with the traps

**Source -> compiled files** (`lake build`). Compile ladder in `stress/run_case.py`: (1) under an address-space
cap (`RLIMIT_AS`, 12 GB) so a hungry compile fails by itself instead of killing the runner; (2) again with Lean's
kernel off (`weakLeanArgs = ["-Ddebug.skipKernelTC=true"]` appended to the lakefile; `compute 16`: 4.3 s/0.88 GB ->
0.25 s/0.43 GB); (3) again with disk as memory (swap file). Large declarations need `set_option maxHeartbeats 0 in`
(Lean's default work limit, 200,000 heartbeats = 2e8 small allocations, applies to its kernel too and is the same on
every machine: "(kernel) deterministic timeout").

**Compiled files -> exports** (`olean-export/`: lean4export at 483e011, patched). One process per module reads that
module's own `.olean` (+ `.olean.server`, `.olean.private`) with `readModuleDataParts` and imports nothing: 50,839
modules in 18-26 min at 1.04 GB. Traps: skip `partial` definitions (nanoda refuses them); print imports unescaped
(a module named `«2d»`); the module system's public `.olean` already stores many theorems as axioms.

**Exports -> tables** (`splitter ingest-modules`): names and levels interned globally, expressions offset per file;
61.5 GB of Riemann export ingested in under 3 min.

**Tables -> chunks** (`splitter plan/emit`). A chunk owns a range of declarations whole. Outside definitions,
opaques, inductives, quot and permitted axioms are copied whole; outside **theorems travel as statements only**
(axiom "stubs"). Duplicate expressions inside a chunk must be merged (nanoda refuses duplicates). Forward references
are skipped. `--whole NAMES` carries named theorems with their proofs; `follow_head` follows a carried proof's head.

**Chunk -> receipt** (`bookkeeper receipt`): feeds the chunk to nanoda on stdin and fingerprints the same bytes
(BLAKE3 Merkle hash per declaration). **Fingerprints must ignore bound-variable names, binder info and `letE`'s
`nondep` flag**: lean4export merges expressions that differ only in those, so they depend on export order (17% of
names differed between two export routes before this was fixed). Receipt = header (`entries_blake3`, kernel verdict,
`binary_blake3`) + 65-byte entries (name hash, class, fingerprint).

**The ladder for one chunk** (`pipeline.py chunks`), and the three ways a kernel run ends without a verdict:
- *refused* (exit 101): the kernel wanted another theorem's proof. Fix: the **hints pass** (`hints/patch_nanoda.py`,
  an untrusted patched nanoda, `NANODA_HINTS=1`) prints `HINT name` for every axiom the kernel tried to unfold and
  does not stop at the first refusal; re-cut with `--whole`; repeat (up to 12 rounds); then depth ladder 0,2,4.
  "Carry proofs N levels deep" alone is wrong: the depth needed has no bound (`unfold 4` needed 5).
- *stack overflow* on deep terms: stack 256 MB -> 1 GB -> 8 GB on one thread. (The old nanoda pin 3a24072 had 16 MB
  compiled in; upstream since 79c9abe takes `stack_size_bytes`.)
- *memory*: one thread (four heavy declarations at once was the real cause on Riemann chunk 34: 11.25 GB with one
  thread on the old kernel, 3.06 GB on the new) -> halve the range -> disk as memory.
Mistaking one ending for another wastes hours (I halved for a stack overflow once).

**Receipts -> table** (`bookkeeper join`): an axiom must be on the permitted list, or be the statement of a theorem
proved in an **earlier** chunk with the same fingerprint; repeated definitions must be identical; a name may be
declared once per chunk. Output: `table_digest` (one digest of the whole accepted library). `compare` matches a
solution against a challenge (statements identical). `gather` takes **accepted receipts only** and searches
artifact folders recursively (a failed attempt once overwrote an accepted receipt of the same name; a single
artifact unpacks without its subfolder).

**Not yet in the join**: which axioms each theorem rests on (what `axiom_scan.py` gives the nightly check). Needed
before the split route can replace `independent-check`.

## 4. Relay: freezing a running job and thawing it on the next runner (`relay.py`, `poc-relay-case.yml`)

What it is: CRIU (v4.3.1, built from source at 3ce556b) dumps the whole process tree of any command; the state
directory travels as a zstd tar artifact; the next leg restores it. Passed: `spin 1000000` (30 s legs) and
`compute 20` (45 s legs), both with the **same table digest** as the uninterrupted run, across Intel and AMD.

Everything that had to be right:
- The job's processes get **high process numbers** (`/proc/sys/kernel/ns_last_pid` set to 400000 before start, and
  to 400000 + 20000 x (legs + 1) before each thaw) so a fresh machine has them free and later children do not collide.
- A tiny shell wrapper is frozen with the job and writes its exit code to a file; the watcher cannot `wait` on a
  thawed process (`--restore-detached`).
- stdin from /dev/null, stdout to a file inside the state directory; **everything the job touches lives under the
  state directory** or is identical on every runner (the system image, an installed Lean toolchain). The exporter
  build and the tools are carried; elan toolchains are reinstalled each leg (same bytes, same paths) **before** the
  thaw, because a download inside the frozen tree would hold a network socket.
- `UV_USE_IO_URING=0` (CRIU cannot dump io_uring), `--manage-cgroups=ignore`, `--timeout 3600`, `--file-locks`,
  `--ghost-limit 1G`. Ubuntu 26.04 has no `libnet1` package: install the same `-dev` packages in every leg.
- **Runners have different processors** (seen: Xeon 8573C, Xeon 6973P-C, EPYC 7763, EPYC 9V74, EPYC 9V45). CRIU
  refuses another kind by default (saved processor state has another layout; "xsave size mismatch"). Answer:
  (a) start the job processor-neutral: `GLIBC_TUNABLES=glibc.cpu.hwcaps=-AVX512F,...,-RTM,-HLE,...` (without `-RTM`
  a job frozen on Intel died on AMD: the C library had picked RTM string routines; a process seen in state "I" is
  one writing a core dump), and blake3 built with `no_avx512` in the bookkeeper; (b) cross with `--cpu-cap=none`
  **only while the job says it may** (file `$RELAY_CROSSABLE`: yes during compile/export, **never during the
  kernel check**, so the trusted stage stays on one processor kind); (c) a crossing that is refused, dies or ends in
  failure is **rolled back** (its state is not uploaded; `relay-<case>-avoid-*` records that processor kind);
  (d) only refusals on the same kind count toward "lost". Waiting for a same-kind machine costs a short leg each.
- Swap is machine state, not process state: the thawing machine re-creates as much as the freezing one had.
- A leg killed by the 6-hour limit uploads nothing; the next leg starts from the previous frozen state.
- Not yet tried: 5-hour legs end to end, a freeze while pages are actually on disk, continuing past the end of one
  workflow run (re-dispatch), frozen states of tens of GB.
- **Disk arithmetic**: swap S and the frozen copy (up to 16 + S GB) share ~89 GB, on both machines => ceiling of
  roughly 45-50 GB of live memory for one indivisible job (S ~ 36 GB; `RELAY_SWAP_GB`).

## 5. Measured laws (the numbers to reason with)

- Checker memory does not track chunk size (same-size chunks: 1.4 to 7 GB). It tracks the hardest declaration.
- For a kernel computation, memory grows **linearly with the number of steps** in both Lean's kernel and nanoda
  (`spin`: 0.19 / 0.7 / 4.9 GB at 1e4 / 1e5 / 1e6 steps; `compute`: 0.45 / 5.1 GB at 2^16 / 2^20). Neither kernel
  gives memory back during one declaration.
- Running from swap is **50-200 times slower** (compute 22: 2.4 h to burn the 2e8-allocation limit that compute 20
  stays under in 43 s). Consistent with ~6,400 random reads/s on the runner's disk.
- For anything that is not one hard declaration, **the compiler is the wall, not the checker**: `bigproof 100000`
  compiles 61 min, checks 19 s; `fanin 100000` 121 min vs 33 s; `modules 10000` 72 min vs 19 s; `width 1000000`
  12 min vs 43 s. **CORRECTION (12-02 21:50): the "superlinear compile" of one big term (2 s, 60 s, 3,672 s for
  1e3, 1e4, 1e5 parts) was mostly not compiling.** Lake always asks `lean` for an editor index (`-i file.ilean`),
  and writing it rescans a line once per reference; my generator put the whole theorem on one line. Checked by me
  on 1e4 parts: `lean -o` 7.4 s, `lean -o -i` 38.9 s, same compiled module. Elaboration of the term itself is close
  to linear, about 38 KB of memory per part, so 1e6 parts still needs about 40 GB but minutes, not days. The same
  correction applies to `fanin 100000` (121 min). `stress/run_case.py` now compiles through a wrapper that skips the
  index (`lean_shim`: `LAKE_OVERRIDE_LEAN=true LEAN_SYSROOT=<shim>`; 1e4 parts through Lake: 8.2 s).
- Frozen states compress 3-13 times with zstd.
- Real records: Riemann 54 chunks, 1,484,733 names, 6.4 kernel-hours, digest 622756aa… (old kernel; clean rerun
  owed). Tengoku tree 36 chunks, 1,903,201 names, digest 0958fec6…7c55 on one kernel version. Stress grid 47 of 51.
- nanoda 7aa17cf vs 3a24072: far lighter (3.06 vs 11.25 GB on the dense Riemann spot), configurable stack, and it
  finishes the five theorems PR 1030 exempts (confirmed in PR 1030's own shard setup: 190-279 s, <= 6.9 GB).

## 6. Decided designs not yet built (enough detail to build them)

**Layer 1b: Lean's own kernel as a separate pass. BUILT 12-03 for the stress harness** (`second_kernel`: the toolchain's own `leanchecker`, run as `lake env leanchecker Mod1 Mod2 …`, replays each module's declarations through Lean's kernel, taking the imports as given; a wrong theorem that compiles with the kernel off is refused there). Still to do: make kernel-off the normal route, cut a hard declaration for this pass as for the other checker, bind the pass to the compiled files by digest. Original note: Compile with the kernel off as the normal route, then run
both kernels over the compiled result as separate, resumable jobs; nothing trusted until both accept; bind each pass
to the compiled files by digest. Candidate tool: lean4checker (replays a module's declarations through Lean's
kernel), one module per job or per chunk; same relay/cut machinery for a hard declaration. Open: its memory when a
module imports a huge closure.

**Layer 2: compressed memory, compressed frozen state.** (a) zram swap (compressed, in RAM) in front of the disk
swap: at 3-4x, 12 GB of RAM holds 36-48 GB and avoids the disk's read limit; (b) never write the frozen job
uncompressed: CRIU `--stream` with criu-image-streamer piped into zstd, or dump onto a compressed filesystem;
(c) then S ~ 60 GB of disk swap + ~40 GB in zram + compressed image (~M/4) fits: ceiling ~100 GB. (d) CRIU
`--lazy-pages` (pages fetched on demand from a page server) is a possible route to memory that lives elsewhere.

**Layer 3: cut one long kernel computation into lemmas** (the check stage's real fix). Goal: replace one theorem
whose check is one huge evaluation by many lemmas, each cheap, plus a short proof of the same statement that chains
them; an untrusted tool makes the lemmas, the unmodified checker checks each in its own chunk.
- Trap: a lemma `t_i = t_j` between two *closed* intermediate terms proved by `rfl` does NOT bound the work: the
  kernel reduces both sides to the end.
- What works: lemmas with a **free variable**, e.g. `∀ m b, spin (m + 100000) b = spin m (flip b)`: the kernel
  runs 100,000 steps and stops at the stuck `spin m …`. The main proof is `Eq.trans` over 100 instances; matching
  `9800000 + 100000` with `9900000` is literal arithmetic, and the kernel compares arguments before unfolding when
  both sides have the same head. This needs the loop's shape, so it is not generic.
- Generic route: a **proof-producing evaluator**: instead of asking the kernel to evaluate, emit the evaluation as
  explicit rewrite steps (equation lemmas + congruence + `Eq.trans`), grouped N steps to a lemma. Proof size is
  linear in steps and cuttable anywhere. Cost: it is the "weeks" program; subcomputations with normal-form results
  (`g x = v`, then `f v = w`) are the natural cut points.
- Entry point in the pipeline: the hints pass already names declarations that are heavy; with the kernel off at
  compile the environment exists, so the tool can run as a Lean metaprogram over it and emit replacement proofs
  (same statement, so join and compare are unaffected).

**Layer 4: cut one enormous proof term into lemmas** (mechanical). Pick closed subterms of the proof of about N
nodes, make each an auxiliary theorem (`aux_k : P_k := subterm`), replace it by the constant. The statements `P_k`
come from an untrusted type inferencer (a patched nanoda can print them); a wrong one is refused. Subterms with
loose bound variables are closed by abstracting over them. Lean does the same thing itself (`_proof_1` lemmas).

**S8 (the real pipeline).** Stall map is in DRIP.md. Design rules: no step loads a whole library or tree in one
process; a unit that cannot be done now stays pending with a next step and never takes its importers with it;
progress outlives any job and any artifact's lifetime. First target: emissary's closure/export (imports the union
of its batch) replaced by per-module reading.

### 6.x The splitter: no single theorem is ever whole (owner's direction, 12-05)

Nothing forces a theorem to be in memory whole. Stock Lean reads, elaborates and checks one declaration at a time,
so one declaration bounds the memory, but that is how the tool is built, not a law. The only bound that stays:
**the largest single declaration the unmodified checker receives must fit** (RAM plus disk-as-memory). Everything
before it can be streamed.
- Trust comes for free. The splitter is untrusted. Its output is a set of small lemmas plus the original theorem,
  whose proof cites them. The unmodified checker checks every piece, and the final statement is compared with the
  original as now. A wrong split is rejected, never wrongly accepted. Only "it always manages to split" needs
  engineering.
- Already partly built inside the front end. Large brackets are parsed only when reached. Large sub-proofs become
  auxiliary theorems with their own statements (term scopes): bigproof 1e6 gave 65,555 to 81,937 names.
- Still whole today:
  - the command's text (read into memory: next, map the file so the text is paged by the OS);
  - the spine of the term being built (one placeholder per pending sibling);
  - the statement itself.
- A statement too big for one piece becomes a tree of definitions. The match with the challenge statement is then
  checked piece by piece (hash per subtree), never whole.
- Inherent cases, where no split exists:
  - one kernel computation whose working set is huge (`compute`, `deep` by `decide`). Bounded by disk-as-memory,
    and in time by freeze-and-pass.
  - a split there changes the proof, so it is the author's job.
- To build:
  1. Map the text instead of reading it.
  2. A standalone splitter pass: source in, project of small declarations out, run before compiling and checked
     only by the checker.
  3. A grid shape with a statement of 1e8 parts, and one with a flat 1e8-element literal.

### 6.y One giant command, compiled by a chain of processes (design, 12-05; from bigproof 1e7's failure)

**Measured.** Inside one command, Lean keeps everything elaborated so far until the command ends: at 100,000
leaves about 2.5 KB a leaf for the statement and as much again for the proof. So bigproof 1e7 needs about 50 GB in
one process. Rolling parts and pausing only happen between commands, and Lean cannot save a process in the middle
of elaborating a term. So memory must not grow with the command.

**The step.**
- Term scopes already finish big sub-terms bottom-up: a proof piece becomes `<decl>._term_k : T := e`.
- Make them also write the piece out and stop the process. When the process passes its memory budget, the command
  is abandoned. Every piece finished so far is written into a part (an ordinary compiled module).
- A replacement list (byte range -> constant name) goes to the driver. The driver rewrites the text so each finished
  piece is just its name, and starts the next process.
- The next process imports the part (mapped from disk, nearly free) and re-reads the shorter command. It goes on
  with the next pieces.
- Each process holds at most its budget plus one piece (a piece is at most FRUGAL_TERM_BYTES of text). The command
  shrinks every round, and the last process elaborates a small command.

**Statement pieces.** A statement too big to hold whole gets the same treatment:
- Each piece becomes `@[reducible] def <decl>._stmt_k := <text>`.
- `⟨a, b⟩` against `_stmt_k` still elaborates, because the expected type is unfolded at reducible transparency.

**Where a 100,000-leaf `bigproof` spends itself (Mac, front end, 12-05 evening).** 88 s, peak 920 MB:
- Memory grows in three phases: about 1.5 KB a leaf while the statement is elaborated, 0.7 KB a leaf for the proof,
  then 270 MB more after the last scope (writing the compiled file). Two guesses were tried and **changed nothing**
  (same output, same peak): storing each scope's result with equal sub-terms shared (alone it doubled the peak,
  the unshared originals stay referenced), and dropping the unknowns of finished scopes (`withNewMCtxDepth`
  keeps them; dropping them saved nothing measurable). Both reverted. What holds the 1.5 KB is still open.
- Time: elaboration 26 s, the kernel 25 s over 2,047 declarations, and **about 30 s writing the compiled file**,
  88% of it in Lean's axiom bookkeeping (`CollectAxioms`, run when the module is written): it walks the statement
  of every auxiliary theorem, and each level of the tree repeats the whole statement below it, so it and the kernel
  grow as n·log n. At 1e7 that is roughly an hour each, inside the last process.
- Statement pieces cure both: an auxiliary theorem's statement becomes one name (`_stmt_k`), so each level costs
  its own size, not the subtree's.
- The join's closure rule (compare, `--solution-closed-over-challenge`) allows extra theorems (proofs) and stepper
  extras, not extra definitions: a `_stmt_k` would be "unexplained" even where no target's statement mentions it.
  **Corrected 17:10:** that closure rule is not what the main path uses (it was dropped from the stepper rung on
  12-03). The main path's join already requires every name a statement mentions to be a checked declaration of
  its table, and DESIGN F3 already says a statement too big for one term is a graph of definitions whose meaning
  is its root. So statement pieces (tier 2, "definitions as pointers") need no bookkeeper change; built as
  FRUGAL_STMT_BYTES (17:11 entry). What a graph statement costs is fidelity, not trust: the theorem's type names
  `_stmt_k` where stock Lean would have the whole term, so it is only for statements too big for one process.
  Tier 1 (put the pieces back) stays open as a fidelity option.

**Build spec for the chain (12-05 17:20; FRUGAL_SPLIT=1, rolling only).** Written before the code so it survives.
1. Record, per command, every piece made (`_stmt_k` def or `_term_k` theorem): its `Declaration`, whether it is a
   statement piece, and the byte range of its syntax *only if* that syntax is the parser's own (canonical source
   info) and the piece took no local variables (applied to nothing).
2. After a scope finishes: if FRUGAL_SPLIT and the process is over FRUGAL_MAX_MB, flag the split and throw an
   interrupt (elaborators do not catch interrupts), so the command stops at once.
3. In `stepCommand`, a flagged command: the part is written from the environment *before the command* plus the
   recorded pieces, added in the order made (addDecl again; a piece that needs anything else the abandoned
   command made, such as a `match_1`, fails to add and is left out, and so is every piece that needs it), with
   the reducibility of statement pieces. Nothing else of the abandoned command is kept, so names Lean generates
   come out the same when the command runs again.
4. The text: each maximal recorded range whose piece was added is overwritten, *same length*, by
   `_root_.<full name>` and spaces (a piece is at least FRUGAL_TERM_BYTES bytes, far longer than its name), in an
   overlay copy of the text the process reads instead of the file, and in the driver's window copy if there is
   one. Same length: every byte offset (windows, cursors, plans, line/column) stays valid. The source id stays
   the original's.
5. The cursor is saved at the start of the command (parser position, scopes, name generators as before it), with
   the piece counter carried on, and the process exits 75. The next process loads the part, reads the shorter
   command and goes on; it may split again.
6. Progress: each split replaces at least one range, or the split is refused (the command goes on in one process
   as today, and fails on memory as today). Bounded: a process holds the budget plus one piece.
7. Fidelity: an identifier where a canonical term was parses to the same position in the tree, and elaborates to
   the piece's constant, which is what the scope returned in place anyway. The checker and the join verify
   everything as always; a wrong rewrite can only fail, never be accepted with a different statement, because a
   statement piece's value is what the original text elaborated to.

**Trust, unchanged for proofs.**
- Every piece is an ordinary declaration checked by the unmodified checker.
- If only proof pieces are lifted, the theorem's statement is exactly the original. Nothing new is trusted.
- If statement pieces are lifted, the theorem's statement is a tree of definition names. The join must then compare
  it with the expected statement with definitions expanded, hash by subtree, never whole ("definitions as pointers",
  a bookkeeper change for the second code owner). Without that change, a giant statement stays a known limit.
- Elaborating a piece on its own can differ from elaborating it in place (expected type, coercions, numerals). Then
  the piece fails or its statement does not match: rejected, never accepted wrongly.

**Two tiers of statement, only the second needs the trust change (12-05 evening).**
- What costs memory and time is elaborating the statement (pending holes, instance searches, info), not the finished
  statement: about 2.5 KB a leaf while elaborating against a few hundred bytes a leaf once finished and shared.
- Tier 1, the finished statement fits one machine: elaborate it in pieces (`_stmt_k`), then declare the theorem with
  the pieces put back (each `_stmt_k` replaced by its value, sharing kept, linear). The statement is then exactly
  the original: the join compares it as today, no bookkeeper change. The proof was elaborated against the pieces; the
  checker unfolds them where needed (they are ordinary definitions it has checked). Extra names `_stmt_k` are
  auxiliary, like `_term_k`.
- Tier 2, the finished statement itself exceeds one machine (the 5 GB theorem): no single process can even hold
  what the checker would receive, so "definitions as pointers" is the only way, and it is the trust change above.
- Bare numbers are a time trap that pieces also cure. `i = i` with no type: Lean picks the default type (Nat) one
  hole at a time and re-tries every other pending instance after each, so time grows with the square of the count
  (stock Lean, Mac: 300 leaves 7 s, 600 28 s, 1,000 84 s; 100,000 would be about 10 days). Elaborated in pieces of
  k leaves, each piece costs k², the whole n·k: linear. Annotated numbers `(i : Nat)` do not have it.

**Order of work.**
1. Find why a leaf of statement costs 2.5 KB (several times its terms). This is a constant factor, but it decides
   whether bigproof 1e7 needs statement pieces at all.
2. Proof pieces written out, with the abandon-and-rewrite loop (no trust change).
3. Statement pieces, plus the comparison with definitions expanded (trust change, fully ready before asking).
4. Grid shapes beyond today's: a statement of 1e8 parts, a flat literal of 1e8 elements.
5. A grid shape of untyped numbers (`i = i`, 1e5 leaves): the time trap, a 10-day command in stock Lean.

## 7. Side track: PR 1030 on the newer checker

Two commits on top of 1030's head 86d31b6, local in the session scratchpad (`pr1030/tengoku`, branch
`feat/independent-check-shards-nanoda-upstream`): A = pin 7aa17cf + `stack_size_bytes` 1 GiB in `nanoda_config` +
`nanoda.patch` re-made (watcher thread only, sha256 84c6f2a4…); B = exempt list emptied (mechanism kept).
Four shards holding the five theorems pass; the full run 46947854762 passes (25 shards, 4,829,584 declarations,
no exemptions). **Opened as competemath/tengoku#1049** into 1030's branch (branch
`feat/independent-check-shards-nanoda-upstream`, head a53637b2), never merged by me; trial branch deleted; needs the second code owner
(`mikaelbashir14096545` owns `.github/` and `scripts/ci/`); delete the trial branch; 1030's description becomes
stale (old stack patch, five exemptions) and needs new wording.

## 8. GitHub Actions traps

Job-level `always()` makes a job uncancellable (use `!cancelled()`). Artifact names and paths cannot contain `:`.
A single artifact matched by pattern unpacks without a subfolder. Runs can take minutes to appear in listings
(`--workflow` listing is more reliable than `--branch`). Results saved only at the end of a long job get lost: one
job per chunk. `paths-ignore` keeps notes from starting runs. Matrix with `max-parallel: 1` gives sequential legs;
a reusable workflow per case gives parallel cases with sequential legs. Organisation limit: 20 runners, shared with
the merge queue. On the Mac: never run sized cases locally, never `pkill` watchers, no foreground sleeps.

## 9. The last gap, and the hunt

**The gap.** One declaration that is enormous for Lean's *elaborator* (the step from source text to terms). The
checker side is covered by layers 2-4; the compile side is not: elaboration of one declaration is one indivisible
process whose memory and (superlinear) time have no bound. `bigproof 1000000` is the generated instance. The real
instance already exists: flt-anthropic's four "toobig" modules (over 14 GB at the source build), which took 86
modules and the final theorem with them. Relay removes the time wall only if time is linear; at x60-x130 per
tenfold, ten times bigger means a year. So only **cutting** answers it for the long run.

**Ideas to test, in the order I believe in them (written before any of it is verified):**
1. *The elaborator is untrusted, so the source may be transformed.* Divide-and-conquer elaboration: replace a
   large syntactic sub-part of the declaration by a placeholder that elaborates instantly and **records what was
   expected there** (local context + expected type); elaborate each recorded sub-part as its own auxiliary lemma in
   its own process (recursively, in parallel on several runners); the final declaration is the skeleton with the
   lemmas plugged in. Same statement, different proof; every cut is validated by the elaborator and then by the
   kernels, so a bad cut can only fail. Natural cut points: tactic-sequence boundaries (the goal state after a
   prefix is a complete description: all earlier `have`s become hypotheses, statements only), bullets/cases
   (independent goals), and term sub-parts with a closed expected type (`⟨a, b⟩`, arguments). Where the expected
   type still has unknowns (elaboration-order dependencies), do not cut there; cut coarser.
2. *If even reading the declaration does not fit*: find candidate cut regions at the text level (balanced
   brackets, `by` blocks, indentation) with a streaming scan, try them, keep the cuts Lean accepts.
3. *A module that is too big as a whole* (many declarations) is cuttable at command boundaries, or simply frozen
   between commands by the relay. First find out which of the two the flt modules are.
4. *Indivisible steps inside elaboration* (one `decide`, one `simp` call): replace the tactic's implementation by a
   cheap one that defers to the kernel (as `decide +kernel` does) and let layer 3 handle it; otherwise layer 2.
5. *Memory that lives elsewhere*: tiered memory (RAM, compressed RAM, disk, remote), e.g. CRIU lazy pages or
   userfaultfd, for the residue that cannot be cut. Cold pages must stay cold for this to be usable.
6. *Proof terms from anywhere*: the pipeline only needs the **statement** from the source (cheap to elaborate);
   the proof may come from the source's own elaboration, a published export, or any other producer. Optional fast
   path only; never a requirement on authors.
7. Escape hatch outside the free-runner rule: a paid large runner for the rare residue. Owner's call, not a design.

**Owner, 20:40: "keep it general remember! after studying fermat, go further and more extreme!"** The answer
must not be shaped around one library. So the hunt is organised by *every way the compile side can be too big*, each
with a generated shape pushed far past what exists today:

| what is too big at compile | exists today? | generated shape | answer (state) |
|---|---|---|---|
| the number of modules (1e6-1e8) | not yet | `modules`, `width` | own scheduler instead of one `lake build`; compile against statement-only files; discard proofs once checked (idea) |
| one module of very many declarations | **yes: Fermat** (below) | `bigfile` 1e6, 1e7 | cut between commands: split the file, or a driver that elaborates command by command and saves the environment (idea); relay for time (built) |
| one declaration: a huge term | not yet | `bigproof` | divide-and-conquer elaboration (prototype in progress) |
| one declaration: a huge tactic script | not yet | `haves` | the same, cut after a prefix of the script (prototype in progress) |
| one tactic call (a `decide`, a `simp`, an imported SAT certificate) | partly (`decide` tables in pdt-lean) | `compute`, `spin` | compile with the kernel off (built); layer 3; a certificate checked in streaming fashion (idea) |
| the statement itself (a theorem whose *statement* is enormous) | not yet | none yet | name sub-statements by definitions; compare fingerprints of the unfolded statement in a streaming way (idea) |
| what a module imports (loading everything it depends on) | approaching: every Fermat file imports all of Mathlib | none yet | import only what is used, found by an untrusted trial pass (idea) |
| a declaration too big even to read into memory | not yet | `bigproof` 1e7+ | find cut regions at text level, keep the cuts Lean accepts (idea) |

One principle under all rows: **at every level (library, module, declaration, proof step, computation) a unit must
be cuttable into pieces that depend on each other only through statements; a piece too big is cut again; where a
unit cannot be cut as written, the untrusted side transforms it until it can.**

**Fermat, measured from its public source (anthropics/fermats-last-theorem at aa2d8b3; 12-02 20:30).** 45,938+ Lean
files, about 1 GB of source; median file 8.6 KB; 12 files over 1 MB (largest 1.65 MB), 327 over 200 KB. The three
largest files I read are **not** one enormous declaration: 572 / 1,237 / 662 top-level declarations each, median
9-14 lines, the largest 140-255 lines, with machine-made names (`t0477`, `d020`). Every file does `import Mathlib`;
the project sets `maxHeartbeats 4000000` (20 times Lean's default) and single lemmas raise it to 12,800,000. So the
real "too big to build in 14 GB" of today is a **module of many small lemmas on top of all of Mathlib**, not one
giant proof: the machine already cuts its proofs into lemmas, and the file is what grew. `probe_build.py` (run for
208b037) measures two of those files on a runner: peak memory per module and the memory curve inside the module.

**Prior art to read:** Coq's `.vos/.vok` (statements compiled first, proofs checked later, in parallel), Coq's
`abstract` tactic and asynchronous proofs, Isabelle's forked proofs, Lean's own asynchronous theorem bodies and
tactic-level incremental snapshots, Mathlib's `extract_goal`, CRIU lazy pages / remote memory systems.

**FOUND AND BUILT (12-02 21:30): a file of very many declarations can be compiled in segments, each in a fresh
process, with output byte-identical to stock Lean** (`frugal/Frugal.lean`, `frugal/run_frugal.py`).
- *The law:* stock `lean` holds about 71 KB per declaration even for one-line theorems (0.77 GB at 5,000, 1.84 GB
  at 20,000; `Elab.async`, the kernel and the linters make no difference). A plain loop over `Frontend.processCommand`
  that drops messages, command syntax and editor information still grows ~22 KB per declaration. So only a **fresh
  process** bounds it.
- *The mechanism Lean already has:* v4.34 has experimental `--incr-save=FILE` / `--incr-load=FILE` /
  `--incr-header-save` (Elab/Frontend.lean: `runFrontend`, `loadIncrSnapshot`, `saveSnap`). Stock `lean` on growing
  prefixes of a file with these flags does continue in fresh processes, but it saves the whole history (50 KB per
  declaration, 752 MB at 15,000) so memory is not reduced. Underneath is `CompactedRegion.save data depRegions
  (allowClosures := true)` / `CompactedRegion.read`, a general saver of any Lean object relative to mapped files,
  plus "the central incr hack": after loading, run the initializers again (`runInitAttrsForModules`).
- *Frugal:* parse header and import as usual; run commands one at a time; when a budget is passed (command count or
  resident MB) save `{cmdState, parserState, count, initModIdxs}` and exit 75; started again, map the imports' files
  (grouped per module: .olean, .server, .private; .ir.sig, .ir), map the saved state, run the initializers, carry on
  from the saved parser position in the same source file; at the end `writeModule`. It is the same module name
  throughout, so private names, scopes, open namespaces and local notations are simply *the state* and need no care.
- *Traps (each cost a crash):* (1) never write a state over the file the process has mapped; (2) **Lean's saver
  cannot write out again an object that itself came from a mapped file** (third generation crashed in
  `object_compactor::to_offset`): so the state is a **chain of links**, each saved with the imports *and all earlier
  links* as `depRegions`, each with its own `key` (the key fixes the mapping address); (3) the count of links is
  kept in `<state>.n`; (4) the saver and the loader must be the identical executable (same toolchain), which also
  means the state is processor-independent, unlike a CRIU image.
- *Measured (Mac, 20,000 one-line theorems):* stock 32 s at 1.84 GB in one process; frugal native, 5,000 commands
  a segment: five processes of 0.52-0.90 GB, 28 s in all; links 50 MB each (10 KB per declaration: fat next to the
  0.9 KB per declaration of the compiled module; to shrink). **The compiled module is byte-identical to stock
  `lean -o`'s.**
- *Done 21:40:* it takes `lean`'s own command line (`-o -i -c --setup -D`, Lake's setup file through
  `Elab.processHeaderCore`), writes an empty `.ilean` and the `.c`; under Lake via `LAKE_OVERRIDE_LEAN=true
  LEAN_SYSROOT=<shim>` and a wrapper that restarts it while it exits 75 (`stress/run_case.py`: `SHIM`, `lean_shim`).
  A four-module project through Lake: all compiled modules byte-identical to stock. Budget: `FRUGAL_MAX_MB` (pause
  threshold; saving can double the memory, so keep it under half the limit), `FRUGAL_MAX_COMMANDS`, `FRUGAL_STATE`.
  Limit compiles by memory really used (cgroup: `systemd-run --scope -p MemoryMax`), never by address space.
- *Still to do:* kernel off by default; links carried between runner jobs (then a file's
  compile survives the six-hour limit without CRIU and on any processor); smaller links; a mutable cell inside an
  earlier link is re-read fresh by the next process (equal results so far; to watch); the Lean internals used are
  version-specific (Fermat is on v4.33.1: check the flags exist there).
- *A long tactic script, fixed without cutting (21:55):* the quadratic memory of a flat script is not inherent.
  `evalSepTactics` (`goEven`/`goOdd`) recurses per step and each level holds a copy of the remaining script
  (`mkNullNode stx.getArgs[1...*]`, for incremental reuse in the editor). Frugal registers a plain loop for
  `tacticSeq1Indented`, `seq1` and `tacticSeqBracketed` **in front of the built-in elaborators** with
  `KeyedDeclsAttribute.addBuiltin tacticElabAttribute key name fn` called before the header is processed (the
  built-in table is a global ref that the environment's table is made from; later entries are tried first).
  This is the general recipe for replacing any elaborator from the driver, with no change to the source and no
  extra import. Result: 0.86 GB at 16,000 steps (linear, about 27 KB a step) and byte-identical modules. Time is
  still superlinear (`resolveLocalName` scans the whole context per identifier: core code, not a table entry).
- *At 1e6 declarations (runner, 22:05):* it finishes (82 min) where stock lean does not, but three limits show.
  (1) The budget must count the process's own memory (`RssAnon`), not mapped files: fixed. (2) **The links are
  about 11-13 KB per declaration, twelve times the compiled module**: each insertion into Lean's persistent maps
  copies a root-to-leaf path, and a link holds those copies; so 1e7 declarations would be over 100 GB of links,
  more than a runner's disk. (3) The last process reads everything to write the module (9.9 GB peak, mostly
  mapped pages). *Idea not yet tried, with its risk:* at a pause, write the declarations so far as a real compiled
  part and let the next process import it (compact, 0.9 KB a declaration). Exact for constants and exported
  extension entries, and private names still resolve if the main module name is kept; **not exact for state that
  is local to an open section or activated by `open`** (local notation, local instances, scoped attributes), and a
  missing local instance could change a later *statement* without any error. Only safe at points where the true
  state and the re-imported state can be shown equal; no way to show that yet. Until then the chain of links is
  the exact route and its ceiling is disk.
- *Fermat's real files (probe, 22:05):* `import Mathlib` alone shows 7.1-7.6 GB per compiler process before the
  first declaration; the largest files add 1-2.5 GB climbing steadily. Unknown yet: how much is mapped file.
  Reported elsewhere: a Mathlib-importing file peaks at 4.0 GB as a `module` against 7.1 GB otherwise.
- *The 12x bloat explained and cut to 3x (12-03 08:22):* `Environment.localRealizationCtxMap` (private) maps every
  local declaration to a `RealizationContext` holding **the whole environment as it stood after that declaration**
  (`enableRealizationsForConst`, called for every pre-definition, theorems included). Each snapshot keeps its own
  array of all extension states alive (~8 KB). `Meta.realizeValue` has a built-in fallback when no snapshot exists
  (`if !env.areRealizationsEnabledForConst forConst then return (← realize)`); `Meta.realizeConst` does not (it
  throws "enableRealizationsForConst must be called ... first"). Frugal erases the entries of theorems after
  commands (amortised: the next sweep comes after a quarter as many commands as snapshots were kept). The private
  field is reached by `unsafeCast` to `EnvFields`, a structure with the same nine fields in the same order: check
  the order against `Lean/Environment.lean` on every toolchain. How to measure such things: save a sub-object with
  `CompactedRegion.save` relative to the import regions and look at the file's size.
- *Frugal is byte-identical to stock `lean -DElab.async=false`, not to stock `lean`.* Lean's parallel elaboration
  (`Elab.async`, on by default on the command line) writes slightly different modules than its sequential mode.
- *What it does not do:* cut inside one declaration. That is the other half (prototype with the helper), still
  needed past about 1e6 steps (27 GB) and for huge terms (38 KB a leaf).

**DESIGN (12-02 22:45, being built): a tactic script cut into segments inside the frugal front end.**
Why: with the plain loop a flat script's memory is linear but its time is still quadratic (a global name is looked
up by scanning the whole local context) and memory is ~27 KB a step: 1e6 steps = ~57 h and ~27 GB. Segments with
a small context make both linear, and each segment can run in a fresh process.
- *Where:* in `seqLoop`, for the top-level tactic block of a declaration, after a budget of steps (or of memory).
- *The cut:* only if exactly one goal is open and neither it nor the hypotheses kept have unknowns (term or
  universe). Let R be the remaining steps. **Prune:** keep the hypotheses whose names occur as identifiers in R,
  plus everything those and the goal depend on, plus instance-implicit ones. Build `stmt := ∀ kept, goal`. Add
  `axiom <decl>._cut_k : stmt` to the working environment, close the goal with it applied to the kept hypotheses,
  and queue the piece `(axiom name, stmt, R, the elaboration context at this point: options, namespace, open
  declarations, level names, declaration name)`. The declaration then finishes normally, resting on that axiom.
- *The pieces:* after the command, the driver elaborates each queued piece itself: a goal of type `stmt`,
  hypotheses introduced under their original names, R run through the same `seqLoop` (which may cut again and
  queue the next piece), giving a value `v_k`. The values are kept in the driver's state (and travel in the
  frugal state chain, so **a fresh process may be started between pieces**). No continuation has to be saved:
  a piece starts from a statement, not from the middle of a computation.
- *No axiom in what is written:* when the module is written, each `._cut_k` axiom is replaced by a theorem with
  the same name and statement and the value `v_k` (the module's list of constants is edited before it is saved).
  The working environment is untrusted; the kernels check the written module, where every piece is a theorem.
- *Safety:* a pruned hypothesis that a later step needed without naming it (`assumption`, `simp [*]`, `omega`)
  makes a piece **fail with an error**; it cannot make it prove something else, because the piece's statement is
  fixed. First fallback: compile that declaration without cuts (as today). Better fallbacks later (re-cut without
  pruning; cut elsewhere).
- *Not covered by this design:* a huge *term* (needs the term cut and the statement cut of the prototype below),
  several goals open at the boundary, `<;>`/`first` across a boundary, a script inside a recursive definition.

**BUILT (12-02 23:55): the script cut, inside the frugal front end** (`frugal/Frugal.lean`; the version before it
is kept as `Frugal.before-cut.lean`; the helper's tests are in `frugal/tests/`, its notes in `README-cut.md`).
- *What it does:* `runScript`/`tryCut` cut the outermost tactic sequence of a **theorem** after `FRUGAL_CUT_STEPS`
  steps (default 2000; 0 = never) when exactly one goal is open, it is a proposition, and nothing kept has
  unknowns; otherwise it tries again a tenth of the budget later. `indexIdents` records once per script the last
  step that mentions each identifier, so pruning is cheap. A `Piece` is the whole script (shared) plus a start
  index and the context (options, namespace, opens, universe names). `drive`/`drain`/`runPiece` run the pieces
  after the command; a piece that errs, contains `sorry`, has unknowns, would rest on its own declaration, or is
  refused by Lean's kernel makes the **whole command run again without cuts** (a line on stderr says so).
  `FRUGAL_MAX_PIECES` and the memory budget allow a fresh process between pieces; the queue and the proofs so far
  are in `Saved`.
- *Two departures from the design:* (1) the `_cut_k` axioms are not replaced by editing the module's constant
  list, because Lean 4.34 also writes a table of "axioms used by each declaration" that `#print axioms` reads in
  importing files; instead `writeModuleWith` replaces the constants in a copy of the kernel environment through two
  functions Lean exports for its kernel bridge (`lean_environment_add`,
  `lean_elab_environment_update_base_after_kernel_add`: **internal symbol names, version-specific**) and then
  Lean's own `writeModule` runs. (2) Only theorems are cut by default: a cut proof inside a `def` changes the
  `_proof_n` constants Lean abstracts, so the definition's value would differ from stock (`FRUGAL_CUT_DEFS=1`
  allows it).
- *Measured by the helper (Mac, flat chain), one process:* 8,000 / 16,000 / 32,000 steps cut every 1,000: 4.8 s,
  9.6 s, 20.1 s (uncut: 8.6 s, 29 s, over 3 min) and 215 / 317 / 550 MB of own memory. **Time is linear, about
  0.6 ms a step.** Checked by me at 16,000 steps: 11.7 s, and `#print axioms` reports none; and after my
  hardening edits: 8,000 steps in three processes, no axioms; a plain 12,000-theorem file in three processes,
  identical bytes to stock lean.
- *What is left is the parser:* memory is still ~14 KB a step and it is **parsing the whole declaration at once**
  (528 MB at 32,000 steps; the process is flat while pieces run). 1e6 steps = ~10 min of CPU but ~14 GB to parse
  and a first state link of ~4 GB (the script is saved once, in the first link). The text-level scan of the
  prototype (`cut-prototype/cut/textscan.py`) is the idea for that; not connected.
- *17 robustness cases* (cut every 3 steps, also with a fresh process after every command and piece): context-
  hungry steps (`assumption`, `simp [*]`, `omega`) -> piece fails -> declaration redone whole -> same theorem;
  several goals at the boundary -> no cut there; `obtain`/`let`/`rename_i`/shadowed names, section variables,
  universes, `namespace`/`open … in`/`set_option … in`, private theorems, two cut declarations: fine;
  `attribute [local simp] … in`, a `where` helper in the rest, a theorem calling itself: fallback; a wrong script
  fails as stock does. Never cut: `mutual` blocks, `module` files, `Elab.async=true`. Not handled: a script long
  only *inside* one step; a later declaration that must unfold a cut proof; each piece gets its own heartbeat
  budget (a script that would time out whole may pass cut).
- *Hardening I added on merging:* the state knows a hash of its source and is dropped if the text changed; the
  links are removed on failure as well as on success; memory is checked every 8 commands, not 64; `lean` options
  that take a value are skipped properly.
- *A trap:* running bare `lean` in a directory without a `lean-toolchain` makes elan install its default
  toolchain (3 GB). Call the pinned binary by path.

**Stepper rung (design, 12-03): how a stepped proof can count for the source as given.** The stepper only
changes proofs, but it needs `import Stepper` + `set_option stepper.enable true` in the file, so the checked module
is not the one the author wrote. Rung: (1) compile the original with `-Ddebug.skipKernelTC=true` (cheap; nothing is
trusted from it) and export it; (2) compile a copy with the two lines added; (3) the unmodified checker checks the
copy, imports included; (4) a trusted comparison (bookkeeper): every constant of the original exists in the copy
with the same type; every non-theorem constant with the same value; the copy's only extra constants are
`<decl>._step_k`/`._val_k` and the stepper's own module. Then the original's statements are proved by checked
proofs. Weak spots: the stepper's `Stepper` module itself enters the checked environment (harmless: it only adds
definitions, checked too); a theorem used later by VALUE (rare, e.g. `decide` on a Prop that unfolds a theorem) is
fine since only proofs of theorems change.

**Trust gap in challenge/solution compare (12-03):** `compare` assumes the challenge table is complete. It is when
the challenge was checked by a kernel (closedness is enforced), not when it is a `--no-kernel` table. Fix: a
closedness check in the trusted bookkeeper for no-kernel joins (every referenced constant present), or require the
challenge to be kernel-checked except for named heavy theorems (their statements only). Until then stepper-rung
passes are not counted.

**Relay trap: runner image updates.** A frozen process keeps host files mapped (libexpat, libc, python); CRIU
checks their size at thaw and refuses a changed one (`has bad size`). Images change about weekly, so any job frozen
for days meets this. Fix built (12-03): carry the mapped host files in the state, bind-mount the carried copy over a
differing host file before restore. Test switch `RELAY_TEST_TAMPER=<file name prefix>` imitates an update. Passed 12-03 (run 47114927393, after a first version that copied nothing: `cp --parents` needs its target folder to exist; count what landed, not what was meant).

**BUILT (12-03 09:00): one enormous term, in the frugal front end** (details in `frugal/README-term.md`, `NOTES.md`).
- `termScope` is registered in front of every built-in term elaborator. For a term of at least `FRUGAL_TERM_BYTES`
  source bytes whose expected type and local context have no unknowns it runs Lean's own elaborator inside
  `Meta.withNewMCtxDepth` + `Term.withSynthesize (postpone := .no)`, then restores the metavariable context, caches
  and pending lists: the sub-term's scratch memory is released. A proof in a theorem body becomes
  `<decl>._term_<k>` (`mkTermTheorem`); statement pieces, data and proofs inside definitions are spliced.
- **More than half of the memory was the parser** (13.3 of 20.6 KB a leaf): `FRUGAL_LAZY_BYTES` makes large
  `( )`/`⟨ ⟩` stretches lazy: `scanBrackets` matches brackets at text level, `lazyCategoryParserFn` wraps
  `Parser.categoryParserFnRef` and pushes a placeholder (a `no_implicit_lambda%` node), `parseLazy` parses the
  stretch with Lean's own parser when the elaborator reaches it. Lazy parsing alone does not help; both: 5.1 KB.
- Safety net: a command that reports any error with either switch on is run again with both off.
- `DESIGN-streaming.md`: the same two entry points give a tactic block that is parsed and run one step at a time
  from the text (pieces as text offsets; empties the first state link). Risk: the text rule for where the block
  ends; a wrong guess is an error and a stock rerun. Not built.
- Async vs sync Lean: `extraModUses` duplicates and `_proof_1_1` vs `_proof_1` names. Nothing else.
- Trap, twice now: anything that runs `lean --print-prefix` (frugal's `findSysroot` too) in a directory without a
  `lean-toolchain` makes elan install its default toolchain. Set `LEAN_SYSROOT` and put the pinned `bin` first.
- Trap: never run a bare `env`/`printenv`/`set` in a shell; the environment holds secrets.

**CUTTING INSIDE ONE DECLARATION: prototype by a research helper (12-02, `cut-prototype/`, Lean 4.34.0-rc2, core
only, measured up to 1e4 on a Mac; its README and 28 test cases are there). Not re-run by me except where said.**
- *Where the cost really is.* Term trees: elaboration near linear (38 KB per leaf). **Flat `have` chains are truly
  quadratic in the elaborator, in time and memory**: 0.9 s/0.49 GB, 1.9 s/0.62 GB, 4.6 s/1.0 GB, 13.3 s/2.1 GB at
  1,000 / 2,000 / 4,000 / 8,000 steps (`resolveLocalName` scans the whole local context per identifier;
  `evalSepTactics.goOdd` copies the rest of the script at every step). My runner run agrees: 1e4 steps 30 s, 1e5
  kills a 16 GB runner. No stock option helps by more than 10%.
- *Term cut works.* A placeholder `cut% k` records the goal there (local context + expected type) as an axiom
  `Cut.goal_k : ∀ ctx, T` saved in the compiled file (never as text); `cut_piece k := <original text>` elaborates in
  another process; in the final pass a proof becomes `Cut.aux_k ctx` and a non-proof piece is spliced in as the
  elaborated term. **Cutting only the proof gains nothing when the statement is as big as the proof: the statement
  must be cut too** (then the 1e4 tree runs in processes of at most 0.32 GB against 0.78 GB). Statement checked
  identical (`Expr ==`), no axioms left, `leanchecker` accepts.
- *Tactic cut works.* `cut_rest k` records every open goal after a prefix of the script; the remaining script runs
  on them in another process; pieces chain. 8,000 `have`s: 2.07 GB uncut, 0.35 GB per piece (17 pieces), but total
  CPU rises (0.3 s to start each process) and **each recorded goal carries its whole context as binders, so the
  total is still quadratic: hypotheses must be pruned at each boundary** (not built).
- *What breaks, always as an error and never as a wrong theorem:* a cut whose expected type still has unknowns
  (`⟨_, cut⟩`, `have := cut`): cut the parent; universe unknowns; a piece that uses the recursion handle or a
  `where`/`let rec` function (no way around found); a cut duplicated by a macro or under `<;>`; a cut inside
  `first | …` (the skeleton commits to the first branch). Private names, `open … in` and local notation break a
  piece in *another module* but not in the **one-module layout**: a snapshot (`--incr-save`) taken just before
  the declaration, every piece started from it (`--incr-load`).
- *Driving it on source nobody edits:* `lean --setup file.json` can replace a module's import list, so a tool
  module is added without touching the source; that module registers elaborators for existing syntax kinds
  (`Term.anonymousCtor`, `Command.declaration`) that run first and fall through; the cut id is the byte offset.
  `LAKE_OVERRIDE_LEAN=true LEAN_SYSROOT=<dir with a wrapper as bin/lean>` makes Lake call a wrapper per module
  (verified by me too). `--incr-save/--incr-load` do not exist in 4.29.1.
- *Too big to parse:* Lean's syntax tree is 52-82 times the source bytes and parsing peaks near 300 times, so 16 GB
  parses about 40-50 MB of one declaration and elaborates about 10 MB. A streaming scanner (comments, strings,
  brackets, `by` blocks by indentation) found the same command boundaries and cut regions as Lean's parser in
  0.4 s and 22 MB; a wrong guess fails in pass 1.
- *Its recommendation:* skip the editor index; run plainly under a memory cap and cut only what fails; one-module
  layout; splice statements and data, reference proofs. Hardest left: context growth in tactic chains, giant
  statements when driven from outside, recursion handles, the snapshot feature being new.

**Prior art, read by a research helper on 12-02 (P = it read the primary page; S = second-hand; not re-verified by me):**
- *Others hit the same wall.* Anthropic cut Fermat's compile cost by "separating theorem statements and proofs into
  different files" (P, anthropic.com/research/formalizing-fermats-last-theorem): the `Theorems/` vs `P2M/Sol/` layout.
  Buzzard ran out of memory compiling its 13M lines (S). Riemann: 17.4M lines, 175,187 modules, kernels peak at
  82.6-98.8 GiB whole, the export step 163 GB (P, math.mit.edu/~drew/grh; lean4 issue 16705). Finite simple groups
  (Axiom): 43.1M lines in 24 days (S). Runner memory doubled once in six years (7 -> 16 GB, Jan 2024): plan for flat.
- *Statements first, proofs later* exists everywhere but only down to one whole proof: Rocq `.vos/.vok` and async
  proofs (opaque proofs only; universe constraints collected late), Isabelle forks proofs as futures, Lean elaborates
  theorem bodies in parallel since v4.19 (`Elab.async`, threads in one process). **Nothing splits below a declaration
  out of process.**
- *Inside one proof, in process:* Rocq `abstract` ("can significantly reduce peak memory use") and `par:` (refuses
  goals with unknowns); Lean core `as_aux_lemma`; the Borel determinacy project's own `abstract` tactic (fresh goal,
  run tactics, `mkAuxTheorem`, assign) "resolved the performance issues" (P, arxiv 2502.03432). Trap: `mkAuxTheorem`
  with metavariables plus let-bindings -> kernel error "declaration has free variables" (lean4 #10705).
  `extract_goal` goes through pretty-printing and may not round-trip: **pass goals as terms, never as text.**
- *The closest working design at scale:* lrat-catcher (P, arxiv 2607.00815): a SAT certificate cut into chunks, each
  chunk its own Lean module that imports only the formula and two serialized **boundary snapshot** modules, not the
  chunk before it. 491 GB of certificate checked in 3.67 GB; 174 TB streamed over 4,882 jobs. Cost: one
  native-evaluation axiom per chunk. Schur-5 (2 PB) and Pythagorean triples (200 TB) were certified the same way,
  piecewise by a verified checker. Lean Four Colour proof: "each check is its own declaration" because "the kernel
  retains every term a computation allocates until the declaration ends" (P, github.com/corun1024/4ct): the same law
  as section 5, found independently.
- *Lean elaborator facts:* `instantiateMVars` was non-linear on chains of delayed-assigned metavariables (lean4
  #5610), fixed in PR #12233 (release unclear): a candidate cause of `bigproof`'s curve. `-DElab.async=false` on a
  proof-heavy file: 10.3 GB/79 s -> 5.6 GB/160 s (P, one report). A Mathlib-importing file peaks at 4.0 GB as a
  `module` vs 7.1 GB otherwise (same report). No switch found to drop info trees in batch mode.
- *Memory elsewhere:* zram about 2:1 by the kernel docs, zswap about 3.6; remote memory needs fast networks; CRIU
  lazy pages defer loading rather than shrink it. Verdict: compression and local disk are a 2-3x safety net, not a plan.
- *The helper's warnings about cutting:* cut only where the goal is closed; the skeleton is sequential (placeholder
  k's goal exists only after steps 1..k-1 ran), so cutting leaves does nothing for a costly spine (long `have`
  chains, growing contexts): the spine must itself be cut into **segments with a boundary state** (the lrat-catcher
  pattern: goals after step k, unused hypotheses cleared, saved as a small compiled file the next segment imports);
  a 1e6-part statement must be cut too, not only its proof; coupled goals (`<;>`, `all_goals`), let-bound
  hypotheses and fresh-name differences are hazards.

**Cheap things this suggests right now:** `-DElab.async=false` as a compile rung (halves memory); one declaration
per process; treat machine-shaped input (certificates) as data for a chunked checker.

**What would count as an answer:** a scoreboard scenario in which `bigproof` passes at 1e6 and 1e7 with time
roughly linear in size and bounded memory per job; the same tool run unmodified on a real "toobig" module; and a
written account of what it cannot cut and why.
