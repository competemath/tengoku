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

## Files

| | |
|---|---|
| `splitter/` | Rust. `ingest` (one streaming pass, fixed-width tables on disk), `plan`, `emit`. |
| `bookkeeper/` | Rust. `receipt`, `join`, `compare`. The only new code a result depends on. |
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

- It checks an export. Making one from source still needs a build.
- One declaration bigger than a runner's memory cannot be cut this way.
- The record it writes is shaped like a `data/intake` manifest line but is its own lane: the library is
  checked on its own toolchain, not ported to the tree's.
