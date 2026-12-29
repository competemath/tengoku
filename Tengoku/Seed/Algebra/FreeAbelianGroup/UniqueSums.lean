/-
Copyright (c) 2025 Yaël Dillies, Paul Lezeau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Paul Lezeau
Changed for Tengoku: copied from Mathlib (leanprover-community/mathlib4 at 3b556f815b81); import paths rewritten.
-/
module

public import Tengoku.Seed.Algebra.FreeAbelianGroup.Finsupp
public import Tengoku.Seed.Algebra.Group.UniqueProds.Basic

/-!
# Free abelian groups have unique sums
-/

public section

assert_not_exists Cardinal StarModule

instance {σ : Type*} : TwoUniqueSums (FreeAddCommGroup σ) :=
  (FreeAddCommGroup.equivFinsupp σ).twoUniqueSums_iff.mpr inferInstance
