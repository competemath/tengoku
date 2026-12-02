# splitcheck (proof of concept)

Checks a Lean proof export that is too big for one machine, on ordinary 16 GB runners, without trusting
whoever made the export and without changing the kernel.

## The problem

`independent-check.yml` exports the whole tree into one file and hands it to nanoda in one go. A kernel
reads the whole file into memory before it starts, so memory grows with the size of the export. The
published export of the Lean proof of the Riemann Hypothesis is 61.5 GB; nanoda needed 89 GB of memory
for it, Lean's own kernel 83 GB.

## The idea

A proof only needs the *statements* of the theorems it uses, never their proofs.

1. **splitter** (untrusted) cuts the export into chunks. A chunk is itself a valid export: some
   declarations in full, the definitions and types they rest on copied whole, and the theorems they use
   written as bare statements ("assumed").
2. **An unmodified kernel** (nanoda) checks each chunk on its own.
3. **bookkeeper** (trusted, about 1,000 lines) streams each chunk to the kernel and fingerprints every
   declaration from the same bytes. Then it joins the receipts: a chunk counts only if its kernel accepted
   it, every assumed statement is the statement of a theorem an *earlier* chunk proved, fingerprint for
   fingerprint, and every repeated definition is identical to the first one.

A wrong split can only be refused. Chunks are independent, so they run in parallel on several runners
and a run can resume; `join` is one cheap pass at the end.

## Making the export without loading the library

Stock lean4export imports the root module and everything under it into one process and keeps one table
of every expression it has printed. That is the step that needs the most memory of all (163 GB for the
Riemann Hypothesis proof), and the step `independent-check.yml` has been stopped in since 21 November 2026.

A compiled module file is self-contained: it *names* the constants of other modules, it does not point
into them. So **olean-export** (lean4export at its pinned commit plus a small patch) reads one module's
own files and prints it, with nothing it imports loaded; what it uses from elsewhere stays a name.
`splitter ingest-modules` takes those per-module exports in import order, and everything after that is
the same. Memory is the size of one module, however big the library.

## Two things learned on the way

- **Bound-variable names are not stable.** lean4export prints one expression for all expressions that
  differ only in the names of bound variables (Lean's `==` ignores them), so which names a file shows
  depends on the order of export. Kernels do not read them. The bookkeeper's fingerprints leave them out;
  with them in, 17% of Lean core's declarations got a different fingerprint from the two export routes,
  and with them out, none do.
- **Lean already ships statements without proofs.** For a module-system file the public `.olean` holds
  most theorems as axioms and the proofs sit in `.olean.private`. The chunks here do the same thing one
  level up.

## Files

| | |
|---|---|
| `splitter/` | Rust. `ingest` (one streaming pass, fixed-width tables on disk), `ingest-modules`, `plan`, `emit`. |
| `bookkeeper/` | Rust. `receipt`, `join`, `compare`. The only new code a result depends on. |
| `olean-export/` | `patch_lean4export.py` (the single-module exporter), `export_modules.py` (a whole library, module by module). |
| `pipeline.py` | Drives plan, chunks (per shard, resumable), join. |
| `tests/tamper.py` | Damages a chunk the way a cheating splitter might; each case must be refused. |
| `report.py` | Run summaries, and a record for a finished run. |
| `run.json` | What the workflow runs. |

## Run it

```bash
splitter ingest export.ndjson tables
SPLITTER=… BOOKKEEPER=… NANODA=… python3 pipeline.py plan --tables tables --work w --target-nodes 20000000
SPLITTER=… BOOKKEEPER=… NANODA=… python3 pipeline.py chunks --tables tables --work w
SPLITTER=… BOOKKEEPER=… NANODA=… python3 pipeline.py join --work w --targets riemannHypothesis
```

On the runners: edit `run.json`, push to `poc/splitcheck`.

## What it does not do

- It starts from compiled files or an export. Compiling the source is still a build.
- It does not yet say which axioms each single theorem rests on (`axiom_scan.py` does, from a whole
  export). The join only says which axioms exist in the checked library at all.
- One declaration bigger than a runner's memory cannot be cut this way.
- The record it writes is shaped like a `data/intake` manifest line but is its own lane: the library is
  checked on its own toolchain, not ported to the tree's.
