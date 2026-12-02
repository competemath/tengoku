# Divide-and-conquer elaboration: prototype

Feasibility study for compiling one enormous Lean 4 declaration in bounded memory.
Toolchain `leanprover/lean4:v4.34.0-rc2`, core Lean only. Nothing here touches a git remote.

`./demo.sh` rebuilds the tools, regenerates the inputs and reruns every demonstration into `./work`
(about 1 GB, about 4 minutes; delete `work/` afterwards). `demo-output.txt` is the output of the last run.

## Findings in five lines

* On the conjunct tree at N = 1e4, 32 of the 38 seconds are not elaboration: they are the `.ilean` writer
  (`lean -i`, which Lake always passes) converting positions on a 150 KB single line, once per reference.
  The same theorem with line breaks, or without `-i`, takes 6 s. Elaboration itself is close to linear
  (about 38 KB of memory per leaf), so N = 1e6 still needs about 40 GB.
* Flat tactic chains are really quadratic inside the elaborator, in time and in memory (2 GB at 8,000 `have`s).
* The cut works for terms, tactic blocks, and pieces of the statement; with statement and proof cut, the
  N = 1e4 theorem compiles in processes of at most 320 MB peak RSS each (plus one fixed 0.8 GB step that
  writes the snapshot), and its statement is the identical `Expr`. `leanchecker` accepts the results.
* `lean --incr-save / --incr-load` (new, experimental) gives pieces the exact scope of the original file.
* The cut can be driven on unmodified source: `lean --setup` adds an import, the import overrides elaborators.

## What is here

| path | what |
|---|---|
| `cut/CutTool.lean` | the elaborators: `cut% k` (term placeholder), `cut_rest k` (tactic placeholder for "the rest of this block"), `cut_record in <command>` (pass 1), `cut_piece k := term` / `cut_piece k => tactics` (pass 2), `cut_load "x.olean"`, `cut_link` |
| `cut/CutAuto.lean` | the same cut driven from outside on unmodified source: elaborators for the existing syntax kinds, injected with `lean --setup` |
| `cut/cutsplit.py` | source-to-source rewriter that inserts the markers (text level; command boundaries from Lean's parser) |
| `cut/runplan.py` | runs the files `cutsplit.py` wrote, one `lean` process per file, reports time and peak memory |
| `cut/autocut.py` | orchestrates the outside-driven flow (`CutAuto`) |
| `cut/textscan.py` | finds command boundaries and cut candidates without parsing (for a declaration too big to parse) |
| `cut/genv.py`, `cut/gen_branch.py` | test inputs: tactic variants of the conjunct tree, flat `have` chains, a branching bullet script |
| `cut/tests/cases/*.lean` | one file per "what breaks" case |
| `cut/tests/private_scope/` | private names, `open`, local notation needed by a piece in another module |
| `tools/Drive.lean` | small frontend driver: per-command parse/elaboration times, info trees on/off, Syntax tree size, command ranges |
| `tools/SameType.lean` | checks that a declaration has the identical type (`Expr ==`) in two .olean files |
| `tools/lean-wrapper-example.sh` | how to get between Lake and Lean without editing a lakefile |
| `tools/t.sh` | wall time + peak RSS of one command |

## The three passes

1. **Record.** `cut_record in <declaration>` elaborates the declaration with the placeholders in record mode.
   Each placeholder adds `axiom Cut.goal_k_i : ∀ (local context), goal` to the environment (binder names kept,
   `let` values kept), closes its goal with it, and the declaration itself is rolled back. The goals are saved
   in the .olean. A goal with metavariables or universe metavariables is an error.
2. **Pieces.** `cut_piece k := <original text>` opens the recorded goal, introduces the hypotheses under their
   original names, elaborates the original syntax, and adds `Cut.aux_k_i` (a theorem for a proof, a definition
   otherwise). One process per piece. A piece can contain cuts itself (`cut_record in cut_piece ...`).
3. **Final.** Without `cut_record`, a placeholder becomes `Cut.aux_k_i ctx` for a proof; for anything else
   (a piece of the statement, data) the elaborated piece is spliced in, so the declaration is the term the
   uncut source would have produced. Checked against the goal there, then by the kernel.

Two layouts for the files:

* **separate modules** (default of `cutsplit.py`): pieces `import` the module that recorded their goal.
  Breaks on private names, `open ... in`, local notation.
* **one module** (`--snap`): `lean --incr-save` takes a snapshot of the elaboration state just before the
  declaration; every later process starts from it with `--incr-load`, so pieces see exactly the scope of the
  original file. Results travel as .olean files read with `cut_load`.

## Running one thing by hand

    cd tools && lake build && cd ..
    mkdir -p work/build
    lean -o work/build/CutTool.olean cut/CutTool.lean
    python3 cut/cutsplit.py term   <file.lean> work Mod --max 20000 --snap --stmt
    python3 cut/cutsplit.py tactic <file.lean> work Mod --chunk 500 --bullet 50 --snap
    python3 cut/runplan.py work Mod --check <Decl.name> --ilean
