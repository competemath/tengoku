# frugal-cut: a tactic script cut into segments, inside the frugal front end

A copy of `splitcheck/frugal/` with the design of NOTEBOOK.md ("DESIGN (12-02 22:45, being built)") implemented.
`Frugal.orig.lean` is the file it started from (`diff Frugal.orig.lean Frugal.lean`). Untrusted, like the original:
the kernels check what it writes. Toolchain `leanprover/lean4:v4.34.0-rc2`, core Lean only.

    lake build                                   # .lake/build/bin/frugal
    FRUGAL_CUT_STEPS=1000 frugal Stress/Haves.lean -o X.olean --module Stress.Haves

## Settings (environment)

| name | meaning | default |
|---|---|---|
| `FRUGAL_CUT_STEPS` | steps of a declaration's outermost tactic block before a cut; `0` = never cut (then the program does what the original does, byte for byte on everything tried) | 2000 |
| `FRUGAL_CUT_MIN_REST` | no cut with fewer steps left | a quarter of `FRUGAL_CUT_STEPS` |
| `FRUGAL_MAX_PIECES` | exit 75 after this many segments in one process (the next process carries on) | no limit |
| `FRUGAL_CUT_KERNEL=0` | do not have the kernel check each segment's proof as it is made | checked |
| `FRUGAL_CUT_DEFS=1` | also cut proofs that sit inside definitions and instances | theorems only |
| `FRUGAL_CUT_LOG=1` | say where each cut was made, and the time and memory of each segment | off |

`FRUGAL_MAX_MB`, `FRUGAL_MAX_COMMANDS`, `FRUGAL_STATE`, `FRUGAL_PLAIN_SEQ` as before. `FRUGAL_MAX_MB` is now also
looked at before every segment.

## What happens

1. `seqLoop` (the plain loop that replaces Lean's tactic-sequence runner) counts nesting. The outermost sequence
   of a `by` block goes to `runScript`; after `FRUGAL_CUT_STEPS` steps it calls `tryCut`.
2. `tryCut` cuts only if: the declaration is a `theorem` (noted by `installDeclarationNote`), exactly one goal is
   open, it is a proposition, and neither it nor the hypotheses kept contain unknowns (term or universe).
   Otherwise it tries again a tenth of the budget later.
   Kept hypotheses: the newest hypothesis of every name the rest of the script mentions (`indexIdents`: every
   identifier and every dotted prefix, with the last step that mentions it; made once per script), every
   unnameable hypothesis, `this`, instances, and everything those and the goal depend on (a real `let` keeps its
   value; a `have` does not drag its value in).
   It adds `axiom <decl>._cut_<k> : ∀ kept, goal`, closes the goal with it, and queues a `Piece`: the whole
   script (one shared array) and the index to start from, plus options, namespace, open declarations and
   universe names at that point.
3. The driver (`drive` / `stepCommand` / `drain`) runs the command to its end, then each queued piece:
   `runPiece` -> `pieceCmd` (scope restored; the scoped instances of the open namespaces switched on again) ->
   `pieceTerm` (a goal of the placeholder's statement, hypotheses introduced under their own names, the rest of
   the script through the same `runScript`, which cuts again). The proof is kept as data (`Saved.values`).
   Each proof is refused if it has errors, `sorry`, unknowns, if it would rest on its own declaration
   (`reachesCut`), or if Lean's kernel does not accept it for the statement.
4. If a piece is refused, the whole command is run again from the state before it, with cuts off, and a line on
   stderr says so (`frugal: piece … failed (…); compiling … again without cuts`).
5. Between pieces the process may stop (exit 75). `Saved` carries the queue, the proofs so far, the state before
   the command, and the cut counter. Same link-chain rules as before.
6. `writeModuleWith`: every `._cut_<k>` axiom becomes a theorem with the same name, universe parameters and
   statement and the kept proof, in a copy of the kernel environment; Lean's own `writeModule` then writes it.
   A placeholder without a proof stops the write.

## Tests

    tests/measure.sh          # the flat chain at 2,000 … 32,000 steps; results in tests/results/measure.txt
    tests/run_cases.sh        # tests/cases/*.lean, a cut every 3 steps; results in tests/results/cases.txt
    MORE_ENV="FRUGAL_MAX_PIECES=1 FRUGAL_MAX_COMMANDS=1" tests/run_cases.sh   # a fresh process at every step
    tests/check.sh <cut.olean> <reference.olean> <Module> <Decl>…             # the checks, on any module

`tests/check.sh` loads the written module in fresh processes: `#print axioms`, `tests/Inspect.lean` (every
constant of the reference module present with the identical type; every `_cut_` a theorem; what else differs),
and `leanchecker` on the module. `tests/run.py` restarts the front end while it exits with 75 and reports time
and peak memory. Everything they generate goes to `work/` (delete it afterwards).

Scripts call the toolchain's binaries by path (`~/.elan/toolchains/leanprover--lean4---v4.34.0-rc2/bin`,
override with `LEAN_BIN`): a bare `lean` in a directory with no `lean-toolchain` makes elan fetch its default
toolchain.

## Not handled

* Parsing. The whole declaration is still parsed in one go: about 14 KB of memory per step at the peak, and
  the first state link holds the whole script (4 KB a step). This is now the largest cost.
* Declarations that are not theorems (unless `FRUGAL_CUT_DEFS=1`), `mutual` blocks, files that are `module`s,
  `Elab.async=true`.
* Several goals open, or unknowns in the goal, at the boundary: no cut there; it is tried again later.
* A script that is long only inside one step (a huge bullet): the budget counts outermost steps.
* Hypotheses used without being named (`assumption`, `simp [*]`, `omega`), `attribute [local …] in`, a `where`
  or `let rec` helper or the theorem itself named in the rest: the piece fails and the declaration is compiled
  again whole, so nothing is gained there.
* A cut proof that a later declaration needs to *compute with* (well-founded recursion unfolded by `decide`):
  in the working environment the piece is an axiom, so that later step would fail. Not seen, not tested.
