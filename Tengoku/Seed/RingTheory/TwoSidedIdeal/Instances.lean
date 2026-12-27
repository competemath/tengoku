/-
Copyright (c) 2024 euprunin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: euprunin
Changed for Tengoku: copied from Mathlib (leanprover-community/mathlib4 at 3b556f815b81); import paths rewritten.
-/
module

public import Tengoku.Seed.RingTheory.TwoSidedIdeal.Basic

/-!
# Additional instances for two-sided ideals.
-/

public section
instance {R} [NonUnitalNonAssocRing R] : NonUnitalSubringClass (TwoSidedIdeal R) R where
  mul_mem _ hb := TwoSidedIdeal.mul_mem_left _ _ _ hb
