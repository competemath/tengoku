/-
Copyright (c) 2021 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
Changed for Tengoku: copied from Mathlib (leanprover-community/mathlib4 at 3b556f815b81); import paths rewritten.
-/
module

public import Tengoku.Seed.Algebra.Group.Shrink
public import Tengoku.Seed.Algebra.GroupWithZero.Action.TransferInstance
public import Tengoku.Seed.Algebra.GroupWithZero.TransferInstance

/-!
# Transfer group with zero structures from `α` to `Shrink α`
-/

public section

noncomputable section

universe v
variable {M α : Type*} [Small.{v} α]

instance [SemigroupWithZero α] : SemigroupWithZero (Shrink α) :=
  fast_instance% (equivShrink _).symm.semigroupWithZero

instance [MulZeroClass α] : MulZeroClass (Shrink α) :=
  fast_instance% (equivShrink _).symm.mulZeroClass

instance [MulZeroOneClass α] : MulZeroOneClass (Shrink α) :=
  fast_instance% (equivShrink _).symm.mulZeroOneClass

instance [Monoid M] [AddCommMonoid α] [DistribMulAction M α] : DistribMulAction M (Shrink.{v} α) :=
  fast_instance% Shrink.addEquiv.distribMulAction M
