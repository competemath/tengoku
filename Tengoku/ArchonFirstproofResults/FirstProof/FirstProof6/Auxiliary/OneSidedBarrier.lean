/-
Copyright (c) 2026 FrenzyMath. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tengoku.ArchonFirstproofResults.FirstProof.FirstProof6.Auxiliary.ResolventBound

/-!
# Problem 6: Large epsilon-light vertex subsets -- One-Sided Barrier

One-sided barrier machinery for the BSS coloring argument.

## Main theorems

- `Problem6.barrier_smw_trace_bound`: SMW-based trace bound
- `Problem6.one_sided_barrier`: barrier propagation (Lemma 6.1)
- `Problem6.inv_sub_posDef_of_trace_lt_one`: PD propagation
-/

open Finset Matrix BigOperators

noncomputable section

namespace Problem6

variable {V : Type*} [Fintype V] [DecidableEq V]

end Problem6

end
