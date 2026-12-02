# The Tengoku tree through the split route: first complete result (2 December 2026)

Run [46918645839](https://github.com/competemath/tengoku/actions/runs/46918645839) joined 36 accepted receipts for the
compiled tree of `main` (cache `cache-20261201T2101Z`; this branch adds nothing under `Tengoku/`).

What it shows: the audit `independent-check.yml` is for, which has stopped in its export step every night since
21 November 2026, finishes on free runners when done this way. 50,839 modules exported one at a time in 18 to 26
minutes with no exporter above 1.04 GB; 1,868,962 declaration lines in 36 chunks, each on its own runner in 3 to
10 minutes; highest kernel memory 8.0 GB with swap off; join accepted with 1,903,201 names
(1,397,390 theorems, 453,535 definitions), table digest `0958fec6…7c55`.

What is weak or missing:

- **It does not say which axioms each theorem rests on.** `axiom_scan.py` does, and a release needs
  `axiom_scan.passed`. The join only shows that the axioms *declared* anywhere are the seven of Lean's prelude. Whether
  any theorem *uses* `sorryAx` or `Lean.ofReduceBool` is not established here. This is the main gap before this could
  stand in for the nightly check.
- `independent-check-split.json` names nanoda `7aa17cf` for everything. That is only true of chunks 10 and 20. The
  other 34 were checked by `3a24072`, the commit the tree pins (see `chunks.json`, column `kernel_binary_blake3`).
  Chunks 10 and 20 overflow that commit's fixed 16 MB stack and cannot pass on it.
- The receipts come from three runs. The per-module route exports every constant of every module, so the name count is
  higher than the 745,847 the whole-export route counted on 21 November; the two numbers are not comparable.
- 4,074 declarations appear in more than one module (Lean lets several modules generate the same auxiliary theorem);
  the first is kept.
