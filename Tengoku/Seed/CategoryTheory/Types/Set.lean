/-
Copyright (c) 2025 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
Changed for Tengoku: copied from Mathlib (leanprover-community/mathlib4 at 3b556f815b81); import paths rewritten.
-/
module

public import Tengoku.Seed.CategoryTheory.Category.Preorder
public import Tengoku.Seed.CategoryTheory.Types.Basic

/-!
# The functor from `Set X` to types

Given `X : Type u`, we define the functor `Set.functorToTypes : Set X ⥤ Type u`
which sends `A : Set X` to its underlying type.
-/

@[expose] public section

universe u

open CategoryTheory

namespace Set

/-- Given `X : Type u`, this is the functor `Set X ⥤ Type u` which sends `A`
to its underlying type. -/
@[simps obj map, implicit_reducible]
def functorToTypes {X : Type u} : Set X ⥤ Type u where
  obj S := S
  map {S T} f := ↾fun ⟨x, hx⟩ ↦ ⟨x, leOfHom f hx⟩

end Set
