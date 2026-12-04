# The intake cannon: a design with no size limit

Status: design, 2026-12-04. Supersedes the piecemeal approach of the stress grid, where each size failure was
answered by giving one machine more room. This document is the whole plan; DRIP.md logs the building of it.

## 0. The one rule

**Every unit of work has a fixed ceiling on memory, disk and time, set by us and not by the input.** A bigger
input means more units, never a bigger unit. Concretely, on a free runner (16 GB RAM, ~114 GB disk after cleanup,
6 h job):

| ceiling | value | enforced by |
|---|---|---|
| memory per unit | 8 GB of the job's own memory (RAM), with disk-backed memory only as a safety margin | memguard cap + fence |
| disk per unit | 40 GB of inputs + outputs + scratch | the unit's planner; the runner's cache evicts |
| time per unit | 4 h, else the unit checkpoints itself and the rest is a new unit | the unit's own checkpoint; relay only as fallback |

How a unit stays under its ceiling: **the planner sizes units from measurements, and a unit that still hits
its ceiling is split and re-planned (split on failure)**, recursively, down to an atomic floor (section 4)
that is bounded by construction. Input size therefore changes only the *number* of units and the total time.
The total time grows linearly with the work, spread over up to 20 runners at once.

What this rules out from now on: a stage that loads "the whole library", "the whole file", "the whole proof" or
"the whole table" into one process. Every such stage is replaced below.

## 1. What must be right, and what may be wrong

Trust rests on two small things, and nothing else:

1. **An unmodified kernel** (nanoda) accepts every piece.
2. **The bookkeeper** (about 1,500 lines of Rust) takes fingerprints of exactly the bytes the kernel read, and
   joins the pieces: every assumed statement was proved elsewhere, every repeated definition is identical.

Everything else (the compiler front end, the exporter, the splitter, all the cutters, the planner, the
orchestration) is untrusted. It may be split, replaced, retried or wrong: a wrong piece can only be refused.

One distinction carries most of the scaling, so it is made explicit:

* **Meaning**: the statements of theorems and the definitions they mention. Meaning must be what the author's
  source says. The cannon itself works out the meaning from the source, and nobody else may supply it.
* **Evidence**: proofs. Any proof of the right statement is as good as any other, and the kernel checks it.
  So evidence may come from anywhere: the cannon's own compile, the author's machine, any helper. The cannon
  never trusts where it came from.

Consequence: the cannon's own work splits into (a) working out meaning, which for real mathematics is small
(statements are short even when proofs are vast), and (b) checking evidence, which can always be cut (sections 3
and 4). Producing evidence (compiling proofs) is a service the cannon also offers on its runners, under the same
ceilings. When one single step of someone else's tactic is too big for any free runner (section 4, floor F1), the
evidence can come from outside, and nothing about trust changes.

Rule for joining meaning to evidence: a proof is accepted for a theorem only if its stated type is
**byte-for-byte the cannon's own elaborated statement** (fingerprint equality, no "equal after computation"),
and the statement mentions only constants whose meaning the cannon itself elaborated.

## 2. The stages

```
source ──fetch──▶ build plan ──compile (rolling parts)──▶ compiled parts ──export per part──▶ exports
   ──index (sharded)──▶ chunk plan ──cut──▶ chunks ──kernel + receipt──▶ receipts ──join (tree)──▶ verdict
   ──axioms per target──▶ promotion (tentative → staging → trusted)
```

Each stage's unit, its ceiling, how it splits, and what exists today:

| stage | unit | grows with input today? | how it stays bounded | today |
|---|---|---|---|---|
| fetch | one module's source, or one pack of modules | no | partial clone; fetch per module | fine at today's sizes |
| build plan | the module graph, on disk | yes (whole graph in one Lake process) | graph stored as sorted files; planner streams it | **to build** |
| compile: many files | one module | per-file overhead (0.5 s) | own scheduler instead of Lake; modules spread over runners by graph level | **to build** |
| compile: one big file | one **part** (a run of commands of the file, written as its own compiled module) | **yes** (one result, 46 GB to write; state 48 GB) | rolling parts (2.1) | **building now** |
| compile: one big proof | one segment of a tactic script / one term scope | partly | existing cuts (`FRUGAL_CUT_STEPS`, term scopes), extended to every declaration kind | partly built |
| compile: imports | what one part must load | **yes** (every part loads all before it) | pruned imports (2.2) | **to build** |
| export | one part | no (per module already) | `olean-export`, per part | built |
| index | one shard of the name → declaration table | **yes** (one table on one disk) | tables sharded by name hash over runners (2.4) | **to build** |
| chunk plan | one shard | yes | planner works per shard, streaming | **to build** |
| cut | one chunk | definitions copied whole | definitions as pointers (2.5); term cutter (2.6) | **to build** |
| kernel check | one chunk | one declaration can be huge | term cutter (2.6) and kernel-work cutter (2.7) | stepper covers one shape |
| join | one node of a tree of receipts | **yes** (one pass over all receipts) | join tree, sort-merge by name hash (2.8) | **to build** |
| axioms per target | one shard | yes | propagated along the graph in topological waves (2.8) | **to build** |
| storage | one volume (≤ 2 GB) of content-addressed blobs | yes | volumes + index; everything but receipts can be made again (2.9) | **to build** |
| orchestration | one job | 256 jobs per run, 6 h per job | chained runs; a ledger of small files on a branch (2.10) | relay + overflow built |

### 2.1 Rolling parts (one big file)

Today the front end runs one command at a time, pauses at a memory budget, and saves a *snapshot of
everything so far*. The snapshot grows with the file, and so does writing the final compiled file.

New: at each pause it **writes what was made since the last pause as an ordinary compiled module of its
own**, `M._frugal.p<k>`, whose imports are the original imports plus earlier parts. The next process loads
earlier parts the way Lean loads any library (mapped from disk, not held in memory) and carries on. The saved
state shrinks to a small *cursor*: where in the file, the open namespaces and sections, options, variables,
universe names. The file's own result `M` is a module importing all parts with the last stretch of commands.

* What Lean writes per part is exactly what was added since the part's imports. Lean's writer already
  collects only constants and attribute entries added after import, so parts are exact by construction.
* Private names and generated names stay the file's own: every process runs with the original module name as
  its main module, so `private` declarations and generated helper names resolve as in one long run.
* Open namespaces and sections are re-entered on resume the way Lean enters them (push a scope, activate
  scoped entries for each open namespace).
* `local` attributes, notations and instances are not saved in compiled files. So a part boundary is placed
  only where no `local` declaration is in force: never inside a section that has one. In the worst case no
  boundary is found and the file behaves as today.
* Tactic-script cuts in progress: no boundary while a declaration's pieces are pending.
* Fidelity check: on small and medium files, the rolling result is compared with a plain compile,
  declaration by declaration (names, statements, kinds). Then the unmodified kernel checks the pieces as usual.

Bounded: per process, the working memory is the budget; the disk is the parts themselves, which are the
output and no larger than it. There is no snapshot, and no final giant write.

### 2.2 Pruned imports, windowed text, committed windows (a process holds only its stretch)

Loading all earlier parts costs memory in proportion to everything before (the name table alone is about 100
bytes per declaration). At a billion declarations that breaks. Built 12-04 (`FRUGAL_PRUNE=1`, `frugal/driver.py`
runs the processes; "Pruned imports" in `Frugal.lean` is the exact rule):

1. **Global and plain parts.** When a part is written it is marked *global* if it holds anything a later
   command could pick up without naming it: any command other than declarations, `mutual`, `variable`,
   `universe` and scope commands; any extension entry outside a short allowlist (declaration ranges, docs,
   compiler data, ...); or a new namespace. Global parts are always loaded. Their number grows with the amount
   of state a file sets up, not with the number of proofs.
2. **Plan, then run.** A process first reads ahead without compiling (a *window*, up to `FRUGAL_WINDOW`
   commands, default 20,000) and lists every identifier-like word in it. The driver looks each word up in an
   index on disk (word = last name component → parts that define such a name; so every namespace a word could
   resolve to is loaded, and "ambiguous" and overload resolution stay exactly as in a full load). A second
   process loads the file's imports, the global parts and those parts only, and compiles exactly that window.
   If the named parts are more than a process may load (`FRUGAL_LOAD_MB`), the window is halved and planned
   again, down to one command.
3. **Full load when unsure.** A tactic that searches the whole environment (`exact?`, `apply?`, `rw?`,
   `rw_search`, `hint`, library search, ...) makes the plan "everything". **Any error under a pruned load is
   never reported**: the same window is compiled again with every part loaded. So missing a name can cost time,
   never a different meaning.
4. **Windowed text.** The driver keeps a copy of the file on disk and gives each process only its stretch
   (a plan: 8 MB ahead, doubled while not one whole command fits; a run: exactly its window). Positions in
   messages and in declaration ranges are shifted back to the whole file's lines and columns. No process holds
   the file.
5. **Committed windows.** Lean names each quotation context (`M.<n>._hygCtx`) and must never hand out one
   number twice in a module; the list of numbers taken grows with the file (~220 bytes a command). Each process
   now starts with none, lists those it took; the driver checks them against the index: a clash discards the
   window and runs it again with the clashing numbers given. So nothing a process carries grows with the file.
   Clashes themselves grow with the file (two picks per theorem in a 32-bit space: ~440 re-run windows at a
   million theorems), so the plan also writes where each pick will start (a hash of the command text, then of
   the declaration name) and the driver replays Lean's step-to-the-next-free-number against the index, giving
   the process exactly the taken numbers it will meet: a window then runs once. A pick the plan cannot foresee
   only costs a re-run, as before (12-04 18:45).
6. The file's own module imports all parts (that is its output: the export and checker read it as before).

Measured locally (Mac): 48 of 48 test compiles (24 files: namespaces, `open`, options, sections, `private`,
`local` attributes, auto-bound names, ambiguous names, unfolding, global state, quotation clashes; a new process
every 2 commands) give exactly the constants, types, values and declaration ranges of a plain compile, or fail
alike. `bigfile` at 20,000 and 80,000 theorems: compile processes 528-540 MB at both sizes, plans ~415 MB,
cursor 0 KB, 4 clashes handled.

**Still open, named honestly:**
- A `local` attribute, notation or instance in force across a window end cannot be written into a part; the file
  then runs in the old way (*whole* mode: every part loaded, whole text) from that point. Bounded by its own
  budget only until the next point with no `local` in force. To close: cut windows only where no `local` is in
  force (the planner can see that), so whole mode is never needed.
- A real parse error makes the plan grow its text chunk before the error is reported.
- The index is one SQLite file per compile (sharding: 2.4). The spot audit (a random sample of parts compiled
  again with a full load) is not built.

### 2.3 Many files: sliced imports (built 12-04), then the own scheduler

Importing a module loads every module below it. In a project where each file imports the one before, file `n`
loads `n` files: measured 12-04 on a 1,500-file chain, +0.07 ms per earlier file, so a chain of 100,000 files
costs ~110 h and a million ~10,000 h. Lake's half second per file is the smaller problem.

Built (`FRUGAL_PROJECT_DB`, "Sliced imports" in `Frugal.lean`): one index for the whole project (SQLite, beside
the build) holds every compiled file's constants (with the word each is found by and the project constants its
type, or its value if a definition, mentions), whether the file carries shared state (the same rule as parts:
anything but declarations and scope commands, or a new namespace), its imports and its depth. A file is compiled
against its **slice base** (modules outside the project, and the project files below it that carry shared state,
in the order a full import loads them) plus a **slice**: one generated module holding copies of exactly the
project constants its window names, those of the same name family (`c.*`: constructors, equations, auxiliary
proofs) and what their statements mention. A name counts only if its file is really below this one (a bounded
walk down the import graph, by depth; too long a walk: everything is loaded). Any error under a slice: the window
is compiled again with the real imports. The compiled module is written with its real imports.

Measured locally: a 300-file chain loads 651 modules per file at every depth (the toolchain, the first file, the
slice of one constant), 0.74 s per file, flat; every module identical to a plain compile. A 9-file test project
(shared notation, simp attributes, a structure, unfolding through a copied definition, a diamond, a name that must
stay invisible): all 9 identical.

**Own scheduler (built 12-04, `frugal/schedule.py`).** Lake is quadratic too: it hands each module a setup file
listing every module below it (its import artifacts, transitively), which the compiler reads whole. The scheduler
reads each reachable file's header once into a graph on disk (SQLite), and compiles each module through the driver
as soon as its project imports are compiled, N at a time, giving it nothing but its own file. A missed import only
makes a module wait and run again. The harness uses it whenever the frugal front end runs and the project requires
no package (`build_command`). Measured locally: a generated 500-file chain through the harness path, 386 s, 78
files a minute from the first minute to the last, at most 651 modules loaded and 399 MB per process; the last
theorem loads with no axioms.

**Files as pieces (12-04 19:43).** Under sliced imports every file is written as parts, its last stretch included,
and the module itself only imports them. A later file's slice base holds only the parts that carry shared state
(each with the same-file parts it imports), never a project file whole; everything else comes as copies when
named, and what a loaded part mentions but is not loaded comes along in every slice. A one-line file importing a
file of ten million theorems loads one part of it, not five hundred. Namespaces are not shared state for later files (12-04 20:48):
each file's registered namespaces go into the index (one registering part per name, merged up the imports) and
every slice and plan carries those of the files below, so a file that only opens `namespace X` is not loaded
whole by everything after it.

**Open:** the shared-state parts themselves are loaded whole (in a real library most files have some: the next
piece is to load such a part's *entries* by key, as constants are now; the hard part is that a missing entry may
change a result without an error).

**Design for keyed entries (not built).** Most shared state that grows with a library is *keyed*: instances, simp
lemmas, extensionality lemmas, unification hints and the like live in discrimination trees, looked up by the shape
of a term. Syntax (notations, macros, parsers, options) is not keyed and stays loaded whole; it grows with the
syntax a library defines, not with its theorems. For keyed entries, exactness without a full load:
1. The index stores every keyed entry of every shared-state part under its tree key (the key path, `*` for
   wildcards), beside the constants.
2. The front end is untrusted, so it may carry a small patch: every lookup into a keyed table logs the key path of
   the query.
3. A window first runs with the keyed entries a first guess picks (those whose keys use only constants the window
   names or loads). Afterwards the driver asks the index, for each logged query, whether any entry *not* loaded
   could match it (key matching is decidable on the key paths alone). If none could, the window's result is
   exactly that of a full load; if some could, they are added and the window runs again.
So a missing entry can cost a re-run but can never change a result. The per-window load is the syntax of the
library plus the entries its lookups can reach. Open question before building: how step 2 logs every lookup. Lean's
own traces show instance problems but not simp lookups that found nothing, so it is likely a patched build of the
front end (Lean built from source once, cached; the checker stays unmodified). Three processes
per small file (ask, plan, run) where one would do (~0.62 s a file on a runner; the run step no longer imports
its base a second time to see what the slice may leave out: the driver works that out from the index, 12-04 19:10). Projects that require packages still go
through Lake.

### 2.4 Sharded index

The splitter's tables (declarations, names, fingerprints, dependencies) are memory-mapped today, so memory is
small, but all of them sit on one disk and are built in one pass. New: every table is sharded by a hash of the
declaration name into S shards (S chosen so a shard is ≤ 20 GB). Each shard is built on its own runner from
the per-part exports (each runner reads all parts but keeps only its hash range: streaming, bounded). Lookups
across shards are batched: sort the requests by shard, answer per shard, merge back.

### 2.5 Definitions as pointers

A chunk today copies whole every definition its declarations rest on, and what *those* rest on. For a chain of
definitions that is unbounded. New: a definition used only by name (never unfolded during checking) enters a
chunk as a bare statement with a fingerprint of its value, like a proved theorem. One that must be unfolded
comes whole, and the cutter learns which by a trial check: a chunk refused for "could not unfold X" is emitted
again with X whole. The bookkeeper's join already demands that every repeated definition is identical to the
first one; it now also checks that every pointer's value fingerprint matches the definition checked elsewhere.
**This needs a bookkeeper change (trusted code): it is reviewed on its own and tested with tampering before use.**

### 2.6 Term cutter (one huge proof, at the checking side)

A proof term of any size can be cut into pieces of bounded size: choose subterms, state each as an auxiliary
theorem over the variables it mentions (`aux_i : ∀ ctx, T_i := fun ctx => s_i`), and replace each subterm by
`aux_i ctx`. The types `T_i` are computed by an untrusted type inferrer; the kernel checks each `aux_i` and the
rewritten whole. The bookkeeper checks that the rewritten top theorem has the original statement, fingerprint
for fingerprint. Shared subterms (a proof is a graph, not a tree) become one auxiliary theorem each, so the
pieces are as small as the graph's sharing allows. This is the general form of what the stepper does for one
shape.

### 2.7 Kernel-work cutter (a short proof that is expensive to check)

`decide`, `rfl` and any step that the kernel accepts "by computation" can be tiny as a term and enormous as work.
An untrusted run of the checker, with a step counter, finds where the work goes. That spot is rewritten as a chain
`e = e₁ = e₂ = … = v`, each link proved by `rfl` and costing at most a fixed number of steps. The intermediate
values `eᵢ` are computed by an untrusted evaluator; a value too big to write as one term is written as a graph of
definitions (2.5). This generalises the stepper (which does it for `decide +kernel` on one shape) to any
computation the kernel is asked to do.

### 2.8 Join tree and axioms per target

The join today is one pass that needs all receipts. New: receipts are grouped into a tree (each node joins at
most K children). A node's claim is "these declarations are proved, these statements are still assumed". Matching
an assumed statement to the place it was proved is done by sorting both sides by name hash and merging, one shard
at a time. The root's claim must assume nothing but permitted axioms. **This is the second bookkeeper change**,
again reviewed and tested with tampering on its own.

Axioms per target: each declaration's set of axioms is the union of its dependencies' sets. That union is
computed in topological waves, shard by shard, and the sets are small (a handful of axioms).

### 2.9 Storage

Large intermediate files (parts, exports, tables, chunks) are content-addressed blobs packed into volumes of
at most 2 GB, uploaded as Actions artifacts, with an index file (blob hash → volume). A runner downloads the
volumes it needs and keeps a local cache with eviction under its disk ceiling. Every blob can be made again from
the source (all steps are deterministic), so losing one to retention costs time, not correctness. Only receipts
and verdicts are kept for good, on a branch, and they are small.

### 2.10 Orchestration

GitHub limits: 6 h per job, about 20 jobs at once, at most 256 jobs per matrix, a time limit per run. So the work
queue is a **ledger**: small JSON files on a branch, one per unit (planned / running / done / failed + why). A
scheduler job takes the next ready units, starts runs for them, and starts its own successor before it stops. Any
number of units and any total time are possible. A unit is idempotent (inputs and outputs by hash), so a lost
runner costs one retry. Long units checkpoint themselves in a portable form (parts and cursors, not memory
images), so they move freely between machines of different kinds and runner images. CRIU-based relay stays only
as the fallback for programs we cannot make checkpoint themselves (someone else's tactic running for ten hours).
Several submissions share the runners fairly: each scheduling round caps how many units one submission takes.

## 3. Every axis, and what bounds it

| axis (what grows) | where it bites | what bounds it |
|---|---|---|
| number of theorems | index, join, axioms | sharding (2.4), join tree (2.8) |
| number of files | each file loads everything below it; Lake overhead, one graph process | sliced imports (2.3, built); own scheduler, graph on disk (2.3) |
| size of one file | compile state, final write, the text itself | rolling parts (2.1), windowed text and committed windows (2.2) |
| everything before a point (imports) | memory of each later part | pruned imports (2.2) |
| size of one proof (elaboration) | tactic script, one term | script cuts and term scopes (exist), every declaration kind |
| size of one proof (checking) | one chunk | term cutter (2.6) |
| cost of one computation | kernel time and memory | kernel-work cutter (2.7) |
| depth of definitions | chunk closure | definitions as pointers (2.5) |
| size of one value (a huge number, list, table) | a term too big to write | a graph of definitions (2.5, 2.7) |
| width of one statement | meaning | a statement is cut like a term (its parts become definitions); its fingerprint is still one |
| time of anything | 6 h jobs | self-checkpointing units, chained runs (2.10) |
| disk | outputs, caches | volumes, cache eviction, per-unit ceiling (2.9) |
| number of units | 256 per matrix, 20 at once | ledger and chained runs (2.10) |
| runner changes | thawing frozen jobs | portable checkpoints; host files carried (built) for the fallback |
| many submissions | starvation | fair rounds (2.10) |
| dependencies (e.g. Mathlib) | checked again and again | receipts are content-addressed: a dependency checked once is reused by hash |

## 4. The atomic floors

Splitting stops somewhere. These are the floors, and why each is bounded or handled:

* **F1, one step of someone else's program** (one `simp` call, one `omega`, a custom tactic). It runs as one
  process we cannot cut. Time: unlimited (relay). Memory: up to RAM plus the disk-backed margin, about 50 GB
  on a free runner. Beyond that, the step is not ours to run: the cannon marks the declaration as *waiting for
  evidence*, and evidence produced anywhere (the author's machine, a large cloud machine, a future runner) is
  checked exactly like its own. Meaning is never outsourced, so this costs nothing in trust. In practice this
  floor concerns elaboration, never checking: checking always cuts (2.6, 2.7).
* **F2, one kernel step**: one primitive operation (one big-number multiplication, one substitution). It is bounded
  by the size of its arguments, which 2.5 and 2.7 already bound.
* **F3, one statement**: meaning cannot be outsourced. A statement is elaborated by the cannon as a term like any
  other, under term scopes. A statement too big to write as one term becomes a graph of definitions, and its
  meaning is the graph's root.
* **F4, the bookkeeper's own work per node**: bounded by the tree's fan-out K and the shard size.

## 5. Why splitting never changes what is accepted

* Rolling parts and pruned imports change *how* the compiler is run, not what it is given. A missing name is an
  error and a retry, never a different meaning. Fidelity is compared with plain compiles on small and medium
  files, and spot audits run at large size.
* Every cutter's output is checked by the unmodified kernel, and the bookkeeper insists the top statements are
  the original fingerprints. A wrong cut is refused, never accepted.
* The only trusted changes are the two bookkeeper extensions (2.5, 2.8). Each lands on its own, with tampering
  tests (`tests/tamper.py` extended: forged pointer, forged child claim, missing shard, duplicated shard), and is
  named for the second code owner's review only once it is fully ready.

## 6. How it is shown to work: the scaling ladder

The stress grid tests sizes. The ladder tests the rule. For every axis in section 3 there is a generator knob,
and each shape runs at 1×, 10× and 100×. **Pass means: the peak memory and disk of every unit stay flat (within
25%) as the input grows, and the total work grows about linearly.** A unit whose peak grows with the input is a
bug in the design, whether or not the run passed. The grid's 60 cases stay as the regression set. "The final"
runs the grid and the ladder together on one commit.

## 7. Build order

Each milestone ships with its ladder rows and is run on the runners before the next starts.

1. **Rolling parts** in the front end (2.1). Ladder: one-file shapes (`bigfile`, `haves`, `width`) at 1e5, 1e6,
   1e7: flat per-process peak, no snapshot, no giant write. Retires the 46 GB write and the 48 GB state.
2. **Unit ceilings and split on failure** in the driver: every stage declares its ceiling, a unit over it is re-planned
   smaller. Ledger for planned units (2.10, first part).
3. **Pruned imports** (2.2) with the name index and the spot audit.
4. **Own module scheduler** (2.3): `modules` at 1e4, 1e5, 1e6.
5. **Sharded index and chunk planning** (2.4).
6. **Definitions as pointers** (2.5), with bookkeeper change 1 and its tampering tests.
7. **Term cutter** (2.6): `bigproof` at 1e6, 1e7, 1e8.
8. **Kernel-work cutter** (2.7), generalising the stepper: `compute`, `spin` at 2^24, 2^28.
9. **Join tree and axioms per target** (2.8), with bookkeeper change 2 and its tampering tests.
10. **Storage volumes and chained runs** (2.9, 2.10, rest): a run of more than 256 units and more than one day.
11. **Evidence from outside** (F1): accept a proof export for a waiting declaration; statement-fingerprint rule.

The grid cases running now (`bigproof`, `bigfile` at 1e7 on the old route, `modules` 1e5) are left to finish as
data points on the old route; their results are not the measure any more.
