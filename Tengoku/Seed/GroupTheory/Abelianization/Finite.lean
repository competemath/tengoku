/-
Copyright (c) 2018 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Michael Howes, Antoine Chambert-Loir
Changed for Tengoku: copied from Mathlib (leanprover-community/mathlib4 at 3b556f815b81); import paths rewritten.
-/
module

public import Tengoku.Seed.GroupTheory.Abelianization.Defs
public import Tengoku.Seed.GroupTheory.Coset.Card

/-!
# The abelianization of a finite group is finite
-/

public section

variable {G : Type*} [Group G]

instance [Fintype G] [DecidablePred (· ∈ commutator G)] : Fintype (Group.Abelianization G) :=
  QuotientGroup.fintype (commutator G)

instance [Finite G] : Finite (Group.Abelianization G) :=
  Quotient.finite _
