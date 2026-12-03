# stepper: one long kernel computation written as many small theorems

Prototype, Lean `v4.34.0-rc2`, core only. Untrusted: it only produces declarations; a kernel checks
every one of them.

A theorem such as `theorem t : spin 1000000 true = true := by decide +kernel` has a proof that is one
kernel computation. It cannot be split, and its memory grows with the number of steps. The stepper
evaluates the statement itself and writes the evaluation down as many small auxiliary theorems, each a
short chain of equation-lemma instances, plus a short final proof of the *same* statement.

Status in one line: it works for both stress shapes and for nine other functions; the largest piece is
constant in size, time and memory; the total is linear. It was measured with Lean's kernel only (not
nanoda), at small sizes only, and the pieces still all live in one module, which is the next obstacle
(see "Limits").

**Version 2 (section 9, `step_emit`)** removes that obstacle: the pieces are written to part files as they are
made, and the producer's memory no longer grows with the output. Sections 1 to 8 describe version 1 and are
still correct for the in-process mode (`Stepper.v1.lean` is the frozen copy of it).

---------------------------------------------------------------------------------------------------

## 1. Design

### 1.1 What comes out

For a declaration `D` the stepper adds three kinds of auxiliary declarations and then the proof of `D`.

```
theorem D._step_k : t_a = t_b := <chain>      -- the computation, at most `chunk` proof nodes each
def     D._val_k  : T := C (C (… D._val_j))   -- a name for every `valChunk` constructors of a big value
theorem D._rule_k : ∀ params fields, proj (mk fields) = field_i := rfl   -- one per structure projection used
```

Real output (`chunk = 6`, `valChunk = 4`, so that it fits on a page):

```lean
theorem Stress.spun._step_0 : spin 10 true = spin 6 true :=
  Eq.trans (Eq.trans (Eq.trans (spin.eq_2 9) (spin.eq_3 8)) (spin.eq_2 7)) (spin.eq_3 6)
theorem Stress.spun._step_1 : spin 10 true = spin 3 false :=
  Eq.trans (Eq.trans (Eq.trans spun._step_0 (spin.eq_2 5)) (spin.eq_3 4)) (spin.eq_2 3)
theorem Stress.spun : spin 10 true = true :=
  Eq.mpr (congrFun (congrArg Eq (Eq.trans spun._step_2 (spin.eq_1 true))) true) (Eq.refl true)

def Stress.compute._val_1 : U := compute._val_0.s.s.s.s.s
theorem Stress.compute._step_9 : U.z.s.s.s.s.add U.z.s = compute._val_0 :=
  Eq.trans (Eq.trans (U.add.eq_2 U.z.s.s.s.s U.z) (congrArg U.s (U.add.eq_1 U.z.s.s.s.s)))
           (id (Eq.refl compute._val_0))
theorem Stress.compute._step_10 : U.z.s.s.s.s.add U.z.s.s.s = compute._val_0.s.s :=
  Eq.trans (U.add.eq_2 U.z.s.s.s.s U.z.s.s)
           (congrArg U.s (Eq.trans (U.add.eq_2 U.z.s.s.s.s U.z.s) (congrArg U.s compute._step_9)))
theorem Stress.compute : (U.pow2 4).even = true :=
  Eq.mpr (congrFun (congrArg Eq (Eq.trans (Eq.trans compute._step_23 (U.even.eq_3 U.z)) U.even.eq_1)) true)
         (Eq.refl true)
```

Every leaf of a chain is one of:

* an instance of an equation lemma of the function (`f.eq_k`), of a matcher (`match_k.eq_j`), or of a
  generated projection rule;
* a library fact for a control construct: `if_pos`/`if_neg`, `dif_pos`/`dif_neg`, `decide_eq_true`/
  `decide_eq_false`, `Bool.true_and` and friends, `cond` equations;
* a Nat literal operation `id (Eq.refl r) : a + b = r` (a table of about 40 operations: `Nat.add … Nat.ble`,
  the `HAdd…HPow` and `Add…Mod` class forms). The kernel does these on big numbers in one step;
* the unfolding of a value name `id (Eq.refl c) : c = body` (one δ-step);
* a small leaf proposition decided by the kernel (`of_decide_eq_true (Eq.refl true)`), only after the
  stepper has seen it finish within a budget (see 1.5).

Leaves are joined with `Eq.trans`, `congrArg`, `congrFun` (and `congrArg (fun x => …)` when a type depends
on the rewritten position, as for matcher discriminants).

### 1.2 The evaluator: values and pending work

A call-by-value abstract machine in `MetaM`, with its own loop and an explicit stack. Nothing recurses
on the data, so a unary number 131,075 deep was evaluated with the default native stack.

* **Control** is one of: evaluate a term, continue a frame, return a value with its proof, evaluate a
  proposition, return a truth value with its proof (a proof of `p` or of `¬ p`).
* **A frame** is an application whose arguments are being evaluated from left to right. It keeps the
  term it started from (`e0`), the term as rewritten so far (`cur`), the proof so far of `e0 = cur`
  and its size in nodes. Other frames wait for a condition (`ite`, `dite`, `decide`, `not`, the two
  halves of `∧`/`∨`).
* **A value** is a literal, a λ, a type, a partial application, a constructor applied to values *that
  the machine itself has registered*, or the name `D._val_k`. The test is constant time (a hash set of
  registered terms); a value is never walked. Terms are kept shared, never traversed as trees.
* **Naming values.** Each registered constructor value carries its size (constructors since the last
  name). When it would pass `valChunk`, the value gets a name `D._val_k` (an `abbrev`-hinted
  definition) and is replaced by the name from then on. So no statement ever contains a term larger or
  deeper than `valChunk` constructors, plus a constant. Pattern matching against a named value asks
  for one unfolding step at the position the pattern needs.
* **One step** = find the first equation lemma whose left side matches (own first-order matcher:
  variables, numerals, `Nat.succ p`, `p + k`, constructor patterns), prove its side conditions
  (`x = 0 → False`, from overlapping patterns), append the instance to the proof of the current frame.
* **Laziness** only where the construct demands it: `ite`/`dite`/`cond`/`&&`/`||` and the alternatives
  of a matcher are not evaluated before the choice is made. Everything else is call by value.
* **Memo.** The result (value + proof) of a sub-evaluation that took at least `memoMin` steps is
  remembered by term. A hit reuses the proof; if that proof is larger than 4 nodes it is first turned
  into a `_step_` theorem so that it is shared and not copied. Bounded at 100,000 entries.

### 1.3 Where it cuts

Size is counted in proof nodes. A cut turns the proof held by a frame into `D._step_k : e0 = cur` and
replaces it by the constant `D._step_k`. Cuts happen:

* when a frame's own proof passes `chunk` (default 1000);
* when a child returns to its parent and the two proofs together would pass `chunk`: the larger of the
  two is cut first. This keeps every piece at `chunk + 3` nodes at most (measured: 1001–1003);
* at a memo hit, as above.

The cut does not depend on what the function does, only on the count.

### 1.4 The final proof, and how the `decide` wrapper is handled

The stock proof is `of_decide_eq_true p inst (Eq.refl true)`: the kernel runs the `Decidable` instance.
The stepper never runs the instance for the statement. It reads the *proposition*:

* `a = b` on data: both sides are evaluated to values `va`, `vb` with proofs `a = va`, `b = vb`. If the
  values are the same term, the final proof is `Eq.mpr (congr… : (a = b) = (va = va)) (Eq.refl va)`.
  Nat numerals that differ: `Nat.ne_of_beq_eq_false`. Other unequal or differently named values: see
  the refusals.
* `∧ ∨ ¬ ≠ True False` are evaluated structurally (`And.intro`, `Or.inl`, …); Nat `≤ < ≥ >` on numerals
  are a leaf with `Nat.decLe`/`Nat.decLt`.
* an inner `decide p`, `if p then …`, `if h : p then …` evaluates `p` the same way and uses
  `decide_eq_true`/`if_pos`/`dif_pos` (or the negative ones). The instance argument is carried along
  untouched and never reduced. A derived `DecidableEq` instance is therefore not unfolded, unless the
  proposition falls under 1.5.

The statement of `D` is not changed; no axioms appear for structural functions (see section 3 for
well-founded ones).

### 1.5 Cheap sub-computations left to the kernel

Only for propositions the stepper has no rule for (for example `a = b` on two small values that are
not the same term, through a derived `DecidableEq`): it finds the instance, runs Lean's own evaluator
under a budget of 20,000 heartbeat units, and if that finishes emits `of_decide_eq_true/false … (Eq.refl _)`
for the kernel to redo. Over budget means refusal. Data sub-terms are never left to the kernel this
way (not implemented; the brief allowed it).

### 1.6 What it refuses

On refusal nothing is added (the environment is restored), the reason is reported, and the stock
tactic proves the theorem as before. Reasons seen in the tests:

* a recursor, `casesOn` or similar applied directly (`Nat.rec …`). Refused whatever the size: where a
  kernel must see through a β-step it would run an applied recursor to the end, so a piece containing
  one is not bounded;
* a statement that is not closed or has universe parameters;
* a rewrite under an argument on which a later type depends, other than matcher discriminants;
* two large values under different names that must be compared, and any inequality of large values;
* a leaf proposition over the budget of 1.5, or with no `Decidable` instance;
* no equation lemma applies, or a constant with no equation lemmas appears in evaluation position;
* the statement is false (the stock tactic then gives its usual error);
* fewer steps than `stepper.minSteps` (the caller's threshold);
* any exception, including Lean's "maximum recursion depth" and a kernel error on a piece.

### 1.7 What a checking kernel must still do by itself

A piece is checked by type inference plus three silent conversions, each constant-size:
(1) Nat literal arithmetic and `Nat.succ n` against a literal; (2) one δ-step to open a `_val_k` name
or an instance; (3) β/ζ at the head of a term after an equation lemma is instantiated. Lean's kernel
does all three cheaply. Another kernel must do the same for the bound to hold there; this was not
tested.

### 1.8 Front ends

* `set_option stepper.enable true`: the unchanged source `by decide +kernel` goes through the stepper
  (a `@[tactic]` override of `decide`; only with `+kernel`), with fallback to the stock tactic.
* `step_decide`: the same as a tactic of its own.
* `step_theorem T`: for an existing theorem `T` (for example compiled with the kernel off) whose proof
  is `of_decide_eq_true … (Eq.refl _)`, `Eq.refl`, `rfl`, or an auxiliary theorem of that shape; adds
  `T._stepped` with the same statement.

Options: `stepper.chunk` (1000), `stepper.valChunk` (256, at most 4096), `stepper.memoMin` (8),
`stepper.minSteps` (0), `stepper.stats` (file for one JSON line per theorem and per piece),
`stepper.verbose`.

---------------------------------------------------------------------------------------------------

## 2. How to run

The folder path contains spaces, so build in a copy (the script does this; no `.lake` is left here):

```sh
sh tests/run_tests.sh <scratch-dir>          # builds, runs tests/{More,Refuse,Env}.lean with the kernel ON,
                                             # compares with tests/expected/*.txt
python3 tests/measure.py <scratch-dir>/build <work-dir> spin 100000    # one measurement -> result.json
python3 tests/summary.py results/*.json      # the table
```

Both scripts set `LEAN_SYSROOT` and `PATH` to the pinned toolchain.

---------------------------------------------------------------------------------------------------

## 3. What was tested

Not special-cased: the code knows no function name from the tests. The functions:

| test | what it exercises | result |
|---|---|---|
| `spin n true = true` | flipping a Bool n times (deep, no data) | stepped |
| `U.even (U.pow2 n) = true` | unary numbers, nested recursion, large values | stepped |
| `sum (rev (upto n)) = …` | lists, accumulator, Nat arithmetic | stepped |
| `binom 16 8 = 12870` | two-argument recursion, repeated sub-calls (memo) | stepped |
| `collatz` with fuel | `if` on Nat tests | stepped |
| `walk` | inner `match`, overlapping patterns, `List.drop`, `List.length` | stepped |
| Bool/list mix | `&&`, `||`, `==`, `List.map` with a λ | stepped |
| `half 1000000 = 20` | well-founded recursion (via `step_decide`; stock `decide +kernel` fails here) | stepped, but see axioms below |
| `∧ ¬ ∨ ≤ ≠` statement | proposition structure | stepped |
| polymorphic `len`, pairs | type arguments, universe levels at instances | stepped |
| `Add U` instance, structure `Acc` | class methods, projections | stepped |
| `Nat.rec` used directly (2 sizes) | | refused, stock proof kept |
| inner `if a = b` with derived `DecidableEq`, small | | stepped with one kernel leaf |
| two equal large values built differently | | refused, stock proof kept |
| false statement | | stock error message |
| `step_theorem` on a kernel-off theorem and on an `rfl` theorem; on a `simp` proof | | first two stepped, third refused |

Evidence per case:

* **Same statement.** `measure.py` prints the hash and the text of the statement type of the original
  and of the stepped theorem from the compiled modules: identical in all ten measured cases. The
  tactic front ends cannot change a statement by construction (they only fill the proof).
* **Axioms.** `#print axioms`: "does not depend on any axioms" for every stepped theorem except the
  well-founded one, which reports `[propext, Quot.sound]`. Those come from Lean's own equation lemmas
  for well-founded definitions. There is no stock proof to compare with: stock `decide +kernel` fails
  on that theorem (the kernel does not unfold a well-founded definition usefully), so the test calls
  `step_decide` directly. For well-founded recursion the stepped proof **depends on these two axioms**.
* **Kernel accepts every piece.** Three ways: compiled with the kernel on (each piece through
  `addDecl`); `checkone --all` (`Kernel.check` on every declaration of the compiled module); and the
  toolchain's `leanchecker Step` on all ten measured modules, no problem reported.

---------------------------------------------------------------------------------------------------

## 4. Measurements

Machine: the owner's Mac (Apple silicon), one process at a time. Every number is one run, not an
average. Times of a few ms vary by about 10–20% between runs.

**How the kernel columns were measured.** `checkone` loads the compiled module in a fresh process and
calls `Kernel.check` on the proof term of each chosen declaration. MB = peak resident memory of that
process minus the same process loading the module and checking nothing. "largest alone" = a fresh
process that checks only the piece that was slowest in the full run.

| case, size | steps | ORIGINAL ms / MB | all pieces ms / MB | largest piece alone ms / MB | theorems + values | max nodes per piece | module MB |
|---|---|---|---|---|---|---|---|
| spin 1e4 | 10,001 | 187 / 54.5 | 53 / 3.1 | 2.6 / 0.7 | 20 + 0 | 1001 | 2.70 |
| spin 1e5 | 100,001 | 2466 / 534 | 504 / 24 | 2.5 / 0.9 | 200 + 0 | 1001 | 26.5 |
| spin 3e5 | 300,001 | 8217 / 1617 | 1501 / 70 | 2.5 / 0.8 | 600 + 0 | 1001 | 79.4 |
| pow2 12 | 6,175 | 95 / 30 | 42 / 2.8 | 2.1 / 0.7 | 26 + 23 | 1002 | 2.28 |
| pow2 14 | 24,611 | 484 / 116 | 139 / 8 | 2.4 / 0.4 | 79 + 95 | 1002 | 8.68 |
| pow2 16 | 98,343 | 2231 / 460 | 517 / 30 | 2.2 / 1.0 | 279 + 382 | 1003 | 34.3 |
| pow2 18 | 393,259 | 9881 / 1836 | 2077 / 117 | 2.2 / 0.9 | 1074 + 1530 | 1003 | 136.7 |
| list 2000 | 8,003 | 108 / 37 | 66 / 4 | 3.6 / 0.9 | 20 + 14 | 1002 | 3.35 |
| list 8000 | 32,003 | 536 / 147 | 260 / 13 | 3.2 / 1.4 | 80 + 62 | 1002 | 13.1 |
| list 32000 | 128,003 | 2439 / 599 | 1013 / 47 | 3.1 / 1.1 | 321 + 248 | 1002 | 52.2 |

The stepper itself (inside the compiling `lean` process; "own" excludes the time Lean's kernel spent
on the pieces during that compile):

| case, size | stepper own ms | stepper MB above baseline | kernel on pieces in-process ms | whole compile, kernel on, module written: s / MB above baseline | deepest stack |
|---|---|---|---|---|---|
| spin 1e4 | 31 | 22 | 81 | 1.4 / 54 | 2 |
| spin 1e5 | 213 | 66 | 814 | 3.3 / 227 | 2 |
| spin 3e5 | 625 | 167 | 2459 | 8.25 / 720 | 2 |
| pow2 12 | 40 | 29 | 131 | 1.48 / 56 | 2,051 |
| pow2 14 | 104 | 42 | 459 | 2.12 / 99 | 8,195 |
| pow2 16 | 375 | 100 | 1641 | 4.94 / 345 | 32,771 |
| pow2 18 | 1550 | 303 | 6006 | 16.7 / 1328 | 131,075 |
| list 2000 | 45 | 25 | 153 | 1.53 / 50 | 2,003 |
| list 8000 | 128 | 47 | 594 | 2.44 / 133 | 8,003 |
| list 32000 | 482 | 130 | 2353 | 6.59 / 431 | 32,003 |

(Baseline of a compile that imports the stepper: 1.33 GB resident, almost all of it mapped Lean
library files.)

The full table with raw values is `results/summary.txt`; raw per-case data is `results/*.json`. The
tables were measured before the last three small edits (recursor refusal, value-expansion budget,
`valChunk` clamp); pow2 16 was measured again with the final build and gave the same counts (661
pieces, same module size) and times within noise (496 ms all pieces, 2.1 ms largest).

### 4.1 Growth laws (from these three or four sizes per case; nothing larger was run)

* **Largest piece: constant.** 2–4 ms, under 1.5 MB, at most `chunk + 3` proof nodes, at every size.
  In the full-module runs a single piece sometimes showed 7–18 ms; the same piece alone took 2–3 ms,
  so this is noise from the run, not the piece.
* **Total check: linear.** 5.0–5.3 µs per step (spin, pow2), about 8 µs per step (list), by `Kernel.check`.
* **Memory to check all pieces:** about 0.23–0.37 KB per step, which is roughly the size of the mapped
  module file, not kernel working memory.
* **Original:** 4.7–5.4 KB per step of memory, and time slightly worse than linear
  (19 → 25 → 27 µs per step for spin).
* **Emitted size:** 2.0 / 3.75 / 3.0 proof nodes per step and 265 / ~350 / ~410 bytes of module per
  step (spin / pow2 / list). One theorem per 500 / ~350 / ~400 steps; pow2 and list also need one
  value definition per ~260 / ~520 steps.
* **Stepper's own time:** linear, about 2 µs per step (spin), about 4 µs per step (pow2, list).
  Its memory: about 0.55 KB per step to hold the pieces; writing the module adds about 1.9 KB per step.

### 4.2 The same modules through `leanchecker` (real `addDecl` replay, whole process)

Baselines: 0.53 s / 369 MB for a module that imports only `Init`; 1.41 s / 1104 MB for a module that
imports the stepper (the stepped modules import it; the originals do not).

| case, size | original s / MB | stepped s / MB |
|---|---|---|
| spin 1e4 | 0.71 / 422 | 1.50 / 1109 |
| spin 1e5 | 3.07 / 903 | 2.24 / 1134 |
| spin 3e5 | 9.04 / 1978 | 3.94 / 1187 |
| pow2 12 | 0.60 / 398 | 1.54 / 1109 |
| pow2 14 | 0.99 / 484 | 1.86 / 1116 |
| pow2 16 | 2.72 / 829 | 3.04 / 1142 |
| pow2 18 | 10.29 / 2209 | 7.38 / 1246 |
| list 2000 | 0.62 / 406 | 1.57 / 1112 |
| list 8000 | 1.06 / 516 | 2.00 / 1123 |
| list 32000 | 3.01 / 958 | 3.78 / 1163 |

Read with the baselines subtracted: memory above baseline is 12–20 times lower for the stepped
version; total time is about 3 times lower for spin and **about the same as the original for pow2 and
list**. So by this checker the stepper buys bounded memory and splittability, not speed. Full
`addDecl` is about 3 times slower per piece than bare `Kernel.check` here; the reason was not
investigated.

### 4.3 Other experiments

* `chunk`, spin 1e5: 200 → 1000 theorems, largest 0.66 ms, total 490 ms; 5000 → 40 theorems, largest
  13.8 ms, total 540 ms; **20000 → Lean's kernel reports "deep recursion detected"** on a piece (the
  chain is left-nested, depth = chunk); the stepper then fell back to the original proof cleanly.
* `valChunk`, pow2 16: 32 → 2978 value definitions, total 561 ms; 4096 → 23 definitions, `Kernel.check`
  total 773 ms and largest 4.6 ms, **but in-process `addDecl` took 18.8 s in total (158 ms for the
  worst piece)**. Cause not investigated. Large value chunks are a bad setting.
* spin 1e6, kernel on, no module written: 12.8 s wall, 1854 MB resident (baseline 1328), stepper
  10.3 s of which 8.2 s is Lean's kernel on the 2000 pieces; worst piece 8.3 ms in-process.
  The original at this size was not run here (it exceeds the 3 GB limit of this machine).

### 4.4 Extrapolations to the target sizes (NOT measured)

* `spin 10000000`: 20,000 theorems, about 2.65 GB of module, 50–80 s of kernel time in total, stepper
  about 21 s. But about 5.3 GB to hold the pieces in one process and about 18 GB more to write one
  module. In its present form this does not fit a 16 GB runner.
* `U.pow2 24`: about 25 million steps, about 69,000 theorems and 98,000 value definitions, about
  8.7 GB of module, a machine stack of 8.4 million frames, about 19 GB in one process. Same problem.

Both need the pieces to leave the producing process as they are made (see Limits, first item).

---------------------------------------------------------------------------------------------------

## 5. What was not tested

* **nanoda or any kernel other than Lean's.** No binary was available locally. The claim "cheap for
  any kernel" rests on 1.7 and is unverified.
* **The target sizes** (`spin 10000000`, `U.pow2 24`), and anything on the GitHub runners.
* The original proof at spin 1e6 on this machine.
* Running inside `frugal`, or any way of spreading pieces over several modules.
* Mutual and nested recursion; derived `BEq`/`Ord`/`Hashable` instances; `Int`, `String`, `Fin`,
  `Array`, `Char`, bit-vector operations; `structure` eta; quotients.
* Real theorems from the library this is meant for. All tests are functions written for the purpose.
* Timings are single runs.

---------------------------------------------------------------------------------------------------

## 6. Limits, and what a real version still needs

1. **Pieces must leave the process.** Per-piece cost is bounded, but the producer holds every piece
   and writes one module: about 2.5 KB per step. At 1e7 steps that is beyond a 16 GB runner. Needed:
   write pieces out in batches (several modules, or a stream a checker consumes), and keep only names.
   This is the main open problem and it is engineering, not a proof problem.
   **Done in version 2 (section 9)**, for the shapes measured there; list-shaped computations still grow slowly.
2. **Another kernel.** Verify 1.7 with nanoda; if it does not open `_val_k` names or do literal
   arithmetic cheaply, the leaves need another form.
3. **Coverage.** Supported: functions with equation lemmas (structural and well-founded), matchers
   including overlapping patterns, constructors, the Nat operation table, `ite`/`dite`/`decide`/`cond`/
   `and`/`or`/`not`, `∧ ∨ ¬ ≠ True False`, `=` on data, Nat order, projections and class methods,
   λ arguments, `let`. Refused: recursors and `casesOn` applied directly, raw projections (`Expr.proj`),
   universe-polymorphic or open statements, dependent arguments that need evaluation, quantified
   propositions and non-Nat relations beyond the small kernel leaf of 1.5.
4. **Comparing large values.** If the two sides evaluate to equal values built along different paths
   (different `_val_` names), the stepper refuses. Proving two large values *unequal* is also refused.
   A piecewise comparison (walk both name chains) is the fix; not written.
5. **Statement sizes.** Bounded by `valChunk` constructors for constructor data. A huge Nat literal is
   a single node, repeated in every step; fine for the kernel, but it is in every statement. A huge
   *argument that is not a value* (for example a long explicit list in the source) is copied into the
   first statements as it is.
6. **Well-founded recursion brings axioms** (`propext`, `Quot.sound`), because Lean's equation lemmas
   for such definitions use them. A stepped statement about a well-founded function is not
   axiom-free. (Stock `decide +kernel` does not prove such statements at all in the one case tried,
   so the override never reaches them; only `step_decide` does.)
7. **`deriving` instances.** `DecidableEq` is only used as a small kernel leaf (1.5). A derived
   instance called on large values, or derived `BEq`/`Ord`, goes through whatever equation lemmas Lean
   gives for it; this was not tried and may meet recursors (refusal).
8. **`Decidable` plumbing.** Statements of the forms in 1.4 only. A proposition whose instance is a
   user-written recursive decision procedure (`∀ x < n, …`, `List.all`-style instances, `Nat.decidableBallLT`)
   is not evaluated in steps: it is a kernel leaf if small, a refusal if not.
9. **Universe and implicit arguments.** Universe levels of polymorphic functions are instantiated from
   the head constant; type arguments are treated as atoms. Tested only on `List α`, pairs and one class.
   Statements with universe parameters are refused. Over-application (a function returning a function)
   and matcher discriminants use a slower path that asks Lean for types.
10. **Call by value.** Unused arguments are evaluated. A function that relies on the kernel's laziness
    to terminate quickly can take far more steps here, or not finish.
11. **Memo.** A bounded heuristic (cost threshold, 100,000 entries, threshold ×4 when full), unlike
    the kernel's own cache. A computation that depends on heavy sharing may blow up; `binom 16 8` is
    the only test of it.
12. **Piece shape.** The chain is left-nested with depth = `chunk`; Lean's kernel hit its recursion
    limit at `chunk = 20000`. Keep `chunk` in the low thousands or emit balanced chains.
13. **`addDecl` cost.** Lean's full `addDecl` is about 3 times slower than `Kernel.check` on these
    pieces, and much slower with large `valChunk` (4.3). Unexplained.
14. **One stepped computation per declaration.** Names are `D._step_k`, `D._val_k`, `D._rule_k`; a
    second `decide +kernel` in the same declaration would clash, is refused, and gets the stock proof.
    The override covers only `decide +kernel`; `rfl`/`by rfl`/`by native_decide` proofs need
    `step_decide` or `step_theorem`.
15. **It adds definitions**, not only theorems (`_val_k`, reducible). A checker that counts or
    restricts auxiliary declarations must allow them.
16. **Deprecated names.** `if_pos`, `if_neg`, `dif_pos`, `dif_neg` are flagged as deprecated in this
    toolchain; a later one may remove them.
17. **Speed.** By the real checker the total is about equal to the original for two of three shapes
    (4.2). Do not expect a faster build, only bounded pieces.

---------------------------------------------------------------------------------------------------

## 7. An incident during this work

`leanchecker` was once started without a module argument (it then replays every module it can find)
and ran past the tool's time limit. It was stopped with `pkill -x leanchecker`, which kills by name.
Another session on the same machine was running `leanchecker` measurements at that time
(`splitcheck/frugal-term/tests/results/`); if one of its processes was running at that moment it was
killed too. This is not known either way. A result from that session around that time that looks
truncated should be run again.

No toolchain was installed: `~/.elan/toolchains` holds `v4.34.0-rc2` and a `v4.29.1` that was there
before this work.

---------------------------------------------------------------------------------------------------

## 8. Files

| file | what |
|---|---|
| `Stepper.lean` | the prototype (about 1050 lines) |
| `CheckOne.lean` | `checkone <Module> [--all \| --none \| --type <decl> \| <decl> …]`: `Kernel.check` replay with per-declaration time |
| `lakefile.toml`, `lean-toolchain` | build (pinned `leanprover/lean4:v4.34.0-rc2`) |
| `tests/More.lean` | nine further functions |
| `tests/Refuse.lean` | refusals, fallback, small leaf, false statement |
| `tests/Env.lean` | `step_theorem` on existing theorems |
| `tests/expected/*.txt` | expected output of the three files (timings stripped) |
| `tests/run_tests.sh` | build in a scratch directory and compare |
| `tests/measure.py`, `tests/summary.py` | one measurement; the table |
| `results/*.json`, `results/summary.txt` | raw data for section 4 |
| `StepLoad.lean`, `tests/Emit*.lean`, `tests/measure_emit.py`, `tests/summary_emit.py`, `results/emit_*.json`, `results/v1foot_*.json`, `results/summary_v2.txt` | version 2, see 9.10 |


---------------------------------------------------------------------------------------------------

## 9. Version 2: the pieces are streamed to part files (`step_emit`)

Status: works, and the producer's memory is flat for the "flip a Bool n times" shape (235 MB at 1e7 steps,
measured) and nearly flat for unary numbers (313 MB at 6.3 million steps), but still grows about 60 B per step for
the list shape (539 MB at 4.1 million steps). Every part was checked by Lean's kernel. Details and every number:
`results/summary_v2.txt`.

### 9.1 The design in brief

This is option (c) of the brief (the stepper's own evaluator writes the pieces to disk as they are made) with the
output cut into several modules as in option (b).

1. A separate generator run (a `.lean` file that imports `Stepper` and the modules that define the functions) says
   `step_emit D "dir" Mod.Prefix : statement`. The stepper evaluates the statement as before.
2. Every piece (`D._step_k`, `D._val_k`, `D._rule_k`, and at the end `D._stepped : statement`) is checked once by
   Lean's kernel inside the generator, written as one line of text to the current part file
   `dir/Mod/Prefix/P<k>.lean`, and then dropped from memory. A part is an ordinary module. It imports `StepLoad`
   (the loader), the modules of the functions, and the previous part. When it reaches about 3 MB (`stepper.partBytes`) the
   next part is started. Each line is `stepper_piece "<text>"`; the loader (`StepLoad.lean`) decodes the text into a
   declaration and gives it to `addDecl`, so the kernel checks it again, for real, when the part is compiled.
3. `dir/Mod/Prefix.lean` imports the last part. The module with the real theorem says `import Mod.Prefix` and either
   `theorem D : statement := D._stepped`, or keeps `by decide +kernel` with `stepper.enable true`: the tactic then finds
   `D._stepped` and uses it **only if its statement is the same term** as the goal; otherwise it works as before (steps in
   process, or the stock proof).
4. The generator is untrusted. A wrong or damaged part gives a declaration the kernel refuses. Nothing is added to the
   environment of the theorem's module except what the parts declare, and `#print axioms` shows none.
5. If the generator refuses (anything v1 refuses, plus anything it cannot write), no part is left, `Mod/Prefix.lean` is
   an empty module, and a warning is printed. The theorem's source (`by decide +kernel`) then gets its stock proof.
   Caution: with `stepper.enable true` that source is tried in process first, with v1's memory. For a computation that is
   too big for that, do not enable the option in that file.

### 9.2 Why the pieces are encoded (not written as Lean source)

Printing a proof term and elaborating it again is not guaranteed to give the same term (hygienic names, implicit
arguments, universe levels, coercions), and it would cost time and memory per piece in the compile of every part. The
text format is an exact copy of the term: three numbered tables (names, universe levels, sub-terms; each sub-term is
written once, so shared structure stays shared) and a closing instruction (`T` theorem, `D` definition unfolded
eagerly, `G` with height, `Q` opaque-hinted). The loader knows only these instructions; it can declare a theorem or a
definition and nothing else (no axioms, no `opaque` constants, no `unsafe`).

### 9.3 How to run

`sh tests/run_tests.sh <scratch-dir>` now also does the streaming test (`tests/EmitDefs.lean`, `EmitGen.lean`, `EmitMain.lean`;
expected output `tests/expected/Emit.txt`): five statements (and one that is refused) through the generator with tiny blocks (parts of 20 KB, stack
blocks of 20 frames, value cache of 2), the parts compiled one by one with the kernel on, then a module that uses them by
name (`:= D._stepped`), through the tactic (`by decide +kernel`), a refused one (`Nat.rec`, falls back to the stock
proof), and a mismatched statement under the same name (the imported pieces are not used). `python3 tests/measure_emit.py
<build> <work> <spin|compute|list> <size> <gen|parts|final>` measures one case; `tests/summary_emit.py results/emit_*.json`
prints the table. The parts are compiled in order by whoever drives the build; the measuring script does it with
`lean -o`. **No lake or CI integration for the parts was written.** `StepLoad` must be loadable when a part is compiled (it
is a precompiled module in `lakefile.toml`; without that Lean interprets it, which was not measured).

Options (all `set_option`): `stepper.partBytes` (3,000,000), `stepper.stackBlock` (20,000), `stepper.valCache` (256),
`stepper.emitCheck` (true), plus the v1 ones (`chunk`, `valChunk`, `memoMin`, `stats`, `verbose`).

### 9.4 What the generator keeps in memory, and why that is bounded

| what | where it goes | bound |
|---|---|---|
| the pending frames of the evaluator (a non-tail recursion leaves one per call, 8 million for pow2 24) | the oldest `stackBlock` frames are written to `stack_<j>.tmp` and read back when the stack runs empty | between 20,000 and 40,000 frames in memory (about 330 B each for pow2, more for list); on disk roughly 100 B per frame (one rough sample), removed when read |
| the definition of every named value `D._val_k` | a file `vals/_val_k.txt` (the same text as in the part) and a cache | `stepper.valCache` (256) definitions in memory; the working environment knows a value by its type only (an axiom); about 2 KB per value on disk |
| the statement of every theorem piece | a file `stmts/_step_k.txt` and a cache | 256 statements in memory; none in the working environment |
| the memo table | as in v1, now also capped by 2,000,000 proof nodes | fixed |
| the value-size table and the prefix table | emptied when they pass 400,000 / 20,000 entries | fixed |
| the projection rules `D._rule_k` | kept whole in the working environment (the stepper reads them back) | one per structure projection |
| names of pieces, one small entry per named value | `St` (hash maps) | about 1 KB per value or theorem: the remaining slow growth |

The in-process check of a piece (Lean's kernel, option `emitCheck`) needs the statements and definitions the piece
cites. They are put into a temporary kernel environment for that one check: the statements of the earlier pieces it cites as
axioms, the definitions of the values it cites and of the values those cite; if the check fails, once more with all reachable
values (up to 100,000 constructors). This uses `lean_environment_add`, an internal function of Lean's own library
(`kernelEnvAdd` in `Stepper.lean`, declared with `@[extern]`). It exists in `v4.34.0-rc2` and may be renamed in another
toolchain; it is used only for this untrusted pre-check, not for what the parts say. In all measured runs the first
guess sufficed (`check_retries` = 0).

### 9.5 Measurements (one run each; the machine was busy, load about 4.5)

Producer = the process that evaluates and writes (v2: the generator; v1: the compile that also writes the module).
Footprint = the process's own peak memory; every Lean process that imports the stepper starts at about 228 MB footprint /
1,330 MB resident (mapped library files).

| case | steps | v1 producer MB | v2 generator MB | v2 largest part compile MB (footprint / resident) |
|---|---|---|---|---|
| spin 1e5 | 100,001 | 421 | 235 | 188 / 715 |
| spin 3e5 | 300,001 | 833 | 232 | 188 / 719 |
| spin 1e6 | 1,000,001 | (not run; over the 3 GB limit) | 232 | 190 / 745 |
| spin 1e7 | 10,000,001 | extrapolated 20,800 | **235 (measured)** | 207 / 1,053 |
| pow2 16 | 98,343 | 514 | 250 | 177 / 704 |
| pow2 18 | 393,259 | 1,310 | 274 | 187 / 723 |
| pow2 20 | 1,572,911 | (not run) | 295 | 189 / 797 |
| pow2 22 | 6,291,507 | (not run) | 313 | 200 / 1,088 |
| pow2 24 | about 25.2 million | extrapolated 68,000 | extrapolated 380 to 650 | extrapolated about 245 / 2,250 |
| list 128000 | 512,003 | (not run) | 316 | 180 / 729 |
| list 512000 | 2,048,003 | (not run) | 401 | 185 / 819 |
| list 1024000 | 4,096,003 | (not run) | 539 | (parts not compiled) |

"Extrapolated" = straight line through the last two measured sizes. spin 1e7 was measured, not extrapolated (generator 109 s,
278 parts, 835 MB of source text, 2.6 GB of `.olean`, parts compiled in 294 s in total). The resident size of a part compile grows with the
total size of the parts it imports (0.16 MB per MB of `.olean`, mapped clean pages), because each part imports the one before.
The footprint of a part compile is flat (177 to 207 MB).

Growth laws, marginal slope between the two largest sizes of a shape: v1 about 2,000 to 2,700 B per step; v2 spin 0.36 B per
step; v2 pow2 3.7 B per step (17.7 between 18 and 20); v2 list 55 to 67 B per step.

Same statement as the original (hash and text, from the compiled modules) and `#print axioms` empty in every case; every
part compiled with the kernel on; first, middle and last part of each case also through `checkone --all` and `leanchecker`
(all fine); largest piece alone 2.3 to 4.5 ms and at most 1,003 nodes.

Time: the whole pipeline is slower than v1 where v1 fits (pow2 18: v1 15 s for everything; v2 12 s generator plus 23 s
for 19 part compiles), because every part is a separate Lean process (about 1 s each) and the parts import each other, so they
cannot run in parallel as they are.

### 9.6 What is still not flat, and what was tried

* **List shape.** The generator grows about 60 B per step (260 B per list element). Not found. Ruled out by experiment on
  list 512000: turning off the in-process check (no change), emptying the Meta caches after every piece (-15 MB), a 20,000
  instead of 400,000 entry value-size table (-10 to -17 MB), a 5,000 instead of 100,000 entry memo (-17 MB). The stack, the
  value definitions and the statements are off the heap now. Extrapolated to 1e7 steps this shape needs about 0.9 GB, so it
  is under the 2 GB target there, but it would pass it at about 2e7 steps.
* **Unary numbers.** Between pow2 18 and 20 the generator grew 17.7 B per step, between 20 and 22 only 3.7 B per step. This looks
  like caches filling up (two of them were large in the first version: 100,000 frames in memory, 1,024 value definitions,
  4,096 statements; lowering them is what brought pow2 22 from 400 MB to 313 MB).
* **Linear import chain.** Part k imports part k-1, so the last part maps all earlier parts and nothing can be compiled
  in parallel. A part usually cites only recent pieces; a shallower import graph (each part imports only the parts it cites)
  would fix both. Not done.
* **Cost.** Generator time is about 1.5 times v1's stepper time at the two sizes that can be compared (spin 1e5, pow2 18);
  writing the text is 18 to 25 % of it (`write_ms` in the stats line): 109 s for spin 1e7, 159 s for pow2 22.

### 9.7 Soundness notes

* The generator is untrusted. What counts is the compile of the parts and of the theorem's module, by Lean's kernel. A part
  whose last piece had `true` changed to `false` was rejected ("application type mismatch"). (A first tampering test, changing
  a literal of the statement, was accepted. That was correct: the changed statement was still a true statement that the same
  proof proves by computation. It shows that tampering tests must use a false statement.)
* Equation lemmas (`f.eq_1` ...) that exist only in the generator's process are written into the first part that
  cites them, as complete families (Lean takes `f.eq_1`, `f.eq_2`, ... to be all the equations of `f`). Several parts, and
  several theorems' part chains, then declare the same lemma; Lean accepts the same lemma coming from several imported modules
  (tested: `tests/Emit*.lean` shares functions between three statements). Matcher equations were exercised by the tests; no
  other kind of auxiliary constant is written.
* The loader cannot declare axioms. The stepper's own state files (`stack_*.tmp`, `vals/`, `stmts/`) are in the part folder
  and are removed when the run ends; a refused run removes the whole folder.

### 9.8 What was not tested

nanoda or any other kernel; the GitHub runners; compiling the parts under lake (they were compiled with `lean -o` one after
the other by the measuring script); real theorems from the library; shapes other than spin, unary pow2 and lists; pow2 24 itself;
list or spin sizes beyond those in 9.5; parts compiled in parallel; `valChunk`/`chunk` other than the defaults in the measured
runs (the small test uses 8 and 50); running the generator and the part compiles inside a sandbox with a 16 GB limit; every
number is one run on a loaded machine.

### 9.9 History of this work (what was inherited, what was changed)

The first helper had written `StepLoad.lean`, the encoder, the part writer, the disk stack and the measuring scripts, and was
cut off in the middle of the loader. On pick-up `Stepper.lean` did not compile (one error, `getConstInfoThm`, in the
writing of equation-lemma families); that was fixed and the streaming test passed. The measurements then showed that value
definitions, and with them the producer's memory, still grew with the number of steps (pow2 22: 511 MB, list 512000: 547 MB). This
version therefore added the disk store for value definitions and for piece statements, the temporary check environment, the
smaller default caches, and the statement test with `ED.d`/`ED.e` in `tests/Emit*.lean`. Results of the earlier build are
not kept (`results/emit_*.json` are all from the final build, except that the producer-only runs for
list 1024000 have no part data).

### 9.10 Files added by version 2

`StepLoad.lean` (the loader), `Stepper.lean` (now with `step_emit`, the encoder, the disk stack, the value and statement stores),
`Stepper.v1.lean` (unchanged v1), `lakefile.toml` (also builds `StepLoad`), `tests/EmitDefs.lean`, `tests/EmitGen.lean`,
`tests/EmitMain.lean`, `tests/expected/Emit.txt`, `tests/measure_emit.py`, `tests/summary_emit.py`, `tests/run_tests.sh`
(runs the streaming test too), `tests/measure.py` (now also records the footprint), `results/emit_*.json`, `results/v1foot_*.json`
(v1 re-measured with the footprint), `results/summary_v2.txt`.
