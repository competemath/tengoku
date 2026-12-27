/-
Copyright (c) 2026 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
Changed for Tengoku: copied from Mathlib (leanprover-community/mathlib4 at 3b556f815b81); import paths rewritten.
-/
module

public import Tengoku.Seed.Algebra.Order.Star.Basic
public import Tengoku.Seed.Algebra.Star.Symmetric

/-! # Symmetric star ordered rings -/

public section

instance (priority := low) {K : Type*} [DivisionRing K] [StarRing K] [PartialOrder K]
    [StarOrderedRing K] : IsSymmetricStarRing K :=
  isSymmetricStarRing_iff_forall_isUnit.mpr fun x ↦
    (zero_lt_one.trans_le <| le_add_of_nonneg_right <| star_mul_self_nonneg x).ne'.isUnit
