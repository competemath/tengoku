/-
Copyright (c) 2025 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
Changed for Tengoku: copied from Mathlib (leanprover-community/mathlib4 at 3b556f815b81); import paths rewritten.
-/
module

public import Tengoku.Seed.Algebra.Order.Nonneg.Module
public import Tengoku.Seed.Topology.Algebra.MulAction
public import Tengoku.Seed.Topology.Order.Nonneg

/-!
# Continuous nonnegative scalar multiplication
-/

public section

variable {R α : Type*} [Semiring R] [PartialOrder R] [SMul R α] [TopologicalSpace α]

instance [ContinuousConstSMul R α] : ContinuousConstSMul (Nonneg R) α where
  continuous_const_smul r := continuous_const_smul r.val

instance [TopologicalSpace R] [ContinuousSMul R α] : ContinuousSMul (Nonneg R) α where
  continuous_smul := continuous_smul (M := R).comp <| Nonneg.continuous_val.prodMap continuous_id
