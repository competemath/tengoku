/-
Copyright (c) 2026 Snir Broshi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Snir Broshi
Changed for Tengoku: copied from Mathlib (leanprover-community/mathlib4 at 3b556f815b81); import paths rewritten.
-/
module

public import Tengoku.Seed.Algebra.Group.Subsemigroup.Basic
public import Tengoku.Seed.Data.Finset.Defs

import Tengoku.Seed.Algebra.Group.Subsemigroup.Membership
import Tengoku.Seed.Order.CompleteLattice.Finset

/-!
# Subsemigroup lemmas

This file contains lemmas about the lattice of `Subsemigroup`s.
-/

public section

variable {M : Type*} [Mul M]

namespace Subsemigroup

@[to_additive]
theorem coe_iSup_eq_iUnion_finset_coe_biSup {ι : Type*} (S : ι → Subsemigroup M) :
    ((⨆ i, S i : Subsemigroup M) : Set M) = ⋃ s : Finset ι, (⨆ i ∈ s, S i : Subsemigroup M) := by
  rw [iSup_eq_iSup_finset, coe_iSup_of_directed <| Monotone.directed_le fun _ _ ↦ biSup_mono]

end Subsemigroup
