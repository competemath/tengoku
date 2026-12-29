/-
Copyright (c) 2026 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser
Changed for Tengoku: copied from Mathlib (leanprover-community/mathlib4 at 3b556f815b81); import paths rewritten.
-/
module

public import Tengoku.Seed.Algebra.GroupWithZero.FunLike
public import Tengoku.Seed.Algebra.GroupWithZero.Hom
public import Tengoku.Seed.Tactic.FastInstance

/-!
# Group-with-zero instances on spaces of zero-preserving morphisms
-/

@[expose] public section

assert_not_exists Ring

namespace ZeroHom

variable {M N : Type*}

instance [Zero M] [MulZeroClass N] : MulZeroClass (ZeroHom M N) :=
  fast_instance% FunLike.mulZeroClass

instance [Zero M] [SemigroupWithZero N] : SemigroupWithZero (ZeroHom M N) :=
  fast_instance% FunLike.semigroupWithZero

end ZeroHom
