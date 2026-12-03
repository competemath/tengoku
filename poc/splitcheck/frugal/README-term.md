# frugal-term: one enormous term in bounded memory

A copy of `splitcheck/frugal/` (the merged front end with the script cut and the snapshot dropping) plus two
features for large terms. `Frugal.merged.lean` is the file it started from; `frugal/Frugal.lean` gained the
snapshot dropping afterwards and that is merged here too, so `diff ../frugal/Frugal.lean Frugal.lean` shows only
the term work. Toolchain `leanprover/lean4:v4.34.0-rc2`, core Lean only. Untrusted, like the rest.

    . tests/env.sh            # ALWAYS first: pins the toolchain's own binaries and LEAN_SYSROOT
    lake build                # .lake/build/bin/frugal
    FRUGAL_TERM_BYTES=2000 FRUGAL_LAZY_BYTES=2000 frugal Stress/Big.lean -o X.olean --module Stress.Big

## Settings

| name | meaning | default |
|---|---|---|
| `FRUGAL_TERM_BYTES` | a term whose source text is at least this long, with a known expected type free of unknowns, is elaborated in a scope of its own | 0 = never |
| `FRUGAL_LAZY_BYTES` | every `( … )` and `⟨ … ⟩` at least this long is skipped by the parser and parsed when the elaborator reaches it | 0 = never |
| `FRUGAL_TERM_LOG=1` | say where each scope was made or abandoned, and why | off |

With both at 0 nothing is installed and the output is byte-identical to `frugal/` (10 files compared).
Lazy parsing alone does nothing for memory; use both, lazy at the same value as scopes or larger.

## What it does

**Scopes** (`termScope`, `mkTermTheorem`, `installTermScope`). `termScope` is registered in front of every
built-in term elaborator. For a large term with a closed expected type and a closed local context it runs Lean's
own elaborator on the same syntax inside `Meta.withNewMCtxDepth` and `Term.withSynthesize (postpone := .no)`,
instantiates the result, checks nothing unknown is left, and puts the metavariable context, the caches and the
elaborator's pending lists back. Inside the body of a theorem a proof becomes
`theorem <decl>._term_<k> : ∀ (local variables used), T`; everything else (a piece of a statement, data, a proof
inside a definition) is returned as the term itself, so statements and definitions are what stock builds. Any
failure in the scope undoes it and Lean's elaborator runs as if the scope had not been tried.

**Lazy parsing** (`scanBrackets`, `lazyCategoryParserFn`, `parseLazy`, `elabLazy`, `openOps`, `installLazy`).
The brackets of the file are matched once at text level. Lean's "parser of a syntax category" (a global the
environment reads when it is made) is wrapped: for `term`, at the start of a large bracket, outside quotations,
it pushes a placeholder that knows the text range and jumps over the text. The placeholder is parsed with Lean's
own term parser, limited to that range, when the elaborator reaches it. Because some elaborators look at syntax
before elaborating it: the placeholder is a `no_implicit_lambda%` node (so implicit lambdas are decided on the
real syntax), and `openOps` parses the placeholders in exactly the positions the operator-tree analysis
(`binop%` …) looks through.

**The net** (`stepCommand`). A command that reports an error while either feature is on is run again from the
state before it with both off. Whatever needs the real syntax (a bracketed binder, a pattern, a nested
`(← …)`) therefore ends as stock would, and error messages are stock's.

## Results (this Mac; own memory = peak memory footprint)

bigproof, both thresholds 2000 bytes (`tests/results/term_measure.txt`, `term_measure_100000.txt`):

| leaves | off | scopes | scopes + lazy |
|---|---|---|---|
| 1,000 | 0.6 s / 114 MB | 0.6 s / 105 MB | 0.6 s / 95 MB |
| 10,000 | 4.7 s / 306 MB | 5.4 s / 234 MB | 5.0 s / 144 MB |
| 30,000 | 15.7 s / 749 MB | 19.1 s / 516 MB | 17.7 s / 231 MB |
| 100,000 | 62 s / 2,160 MB | 90 s / 1,479 MB | 80 s / 602 MB |

fanin: 1,000: 122 / 112 / 99 MB; 10,000: 402 / 297 / 169 MB (7.8 / 9.4 / 8.6 s).

Per leaf between 10,000 and 100,000: 20.6 KB off, 13.8 KB with scopes, 5.1 KB with scopes and lazy parsing.
Parsing alone is 13.3 KB a leaf (measured with `cut-prototype/tools/Drive.lean --parse-only`), which is why
scopes without lazy parsing stop there. Of the remaining 5 KB, 1.3 KB is writing the module; the rest is the
finished terms and the environment (not broken down further).

Every module written with the features on: `#print axioms` shows none, the theorem's statement is the identical
`Expr`, `leanchecker` accepts the module. What differs from the module written without: the proof of the
theorem, the `._term_<k>` theorems, one more entry per piece in the axioms table.

## Tests

    tests/term_measure.sh [sizes] -- [sizes]     # tables above + the checks; results/term_measure*.txt
    tests/run_term_cases.sh                       # tests/term_cases/*.lean, thresholds of 30 bytes; results/term_cases.txt
    MORE_ENV="FRUGAL_MAX_COMMANDS=1" tests/run_term_cases.sh    # a fresh process after every command
    MORE_ENV="FRUGAL_TERM_BYTES=30 FRUGAL_LAZY_BYTES=30" tests/run_cases.sh   # the script-cut cases with the term features on
    lean --run tests/ModDiff.lean a.olean b.olean # two modules of one source, table by table (used for item G)

Generated inputs and outputs go to the scratchpad (`$W` in `tests/env.sh`), not here.

## Not handled

* A large term with no brackets and no closed expected type anywhere (nothing to scope, nothing to skip).
* Deeply nested terms: every lazily parsed bracket adds native stack depth; Lean's recursion limit is
  compensated, the C stack is not.
* Elaborators registered by imported libraries (`@[term_elab]` in Mathlib) run before `termScope` and are not
  wrapped; kinds that only they elaborate get no scope. Their macros and syntax are parsed normally, except that
  a library elaborator that inspects the syntax of its arguments would see a placeholder (then: an error and the
  net, or, if it silently accepts any term there, possibly a different elaboration; none known in core beyond the
  ones handled).
* Auxiliary names created inside a scope by Lean itself (`match_<n>`, `_proof_<n>`) keep stock's numbering in
  everything tested, but the order in which postponed parts are elaborated can differ inside a scope, so the
  numbering could differ in a declaration with several such auxiliaries. Statements are not affected.
* Files that are `module`s and `Elab.async=true`: not tried.
* The linters stock runs on the command's syntax would not see inside a skipped bracket (this front end has
  info trees off, so most do nothing already).

`DESIGN-streaming.md` is the note on making a long tactic block stream (item E). `NOTES.md` is the working log.
