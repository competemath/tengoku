/-
Copyright (c) 2026 FrenzyMath. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tengoku.AndersonConjecture.Anderson.Jensen.NSubring

/-!
# Intersection subring definitions

Defines the subrings A_i = R[x_i, y_j^{-1}] of a Noetherian
local domain T and their intersection, used in the Krull domain
construction of Anderson--Jensen.
-/

noncomputable section
namespace Tengoku.AndersonConjecture end Tengoku.AndersonConjecture open Tengoku.AndersonConjecture 
open Cardinal Ideal Polynomial Set Pointwise

variable {T : Type*} [CommRing T] [IsLocalRing T] [IsNoetherianRing T] [IsDomain T]

section IntersectionDefs

/-- The set A = R[x, y⁻¹] inside T: elements t such that t·yⁿ = f(x)
for some f ∈ R[X] and n ∈ ℕ. This is the image of the localization
of R[x] at the powers of y, embedded in T via evaluation.-/
def _root_.Tengoku.AndersonConjecture.adjoinLocSetY (R : NSubring T) (x : T) (y : R.carrier) : Set T :=
  {t : T | ∃ (f : Polynomial R.carrier) (n : ℕ), t * (↑y : T) ^ n = aeval x f}

/-- The intersection R̄ = A₁ ∩ A₂ as a set in T.-/
def _root_.Tengoku.AndersonConjecture.intersectionSet (R : NSubring T) (x₁ x₂ : T) (y₁ y₂ : R.carrier) : Set T :=
  adjoinLocSetY R x₁ y₂ ∩ adjoinLocSetY R x₂ y₁

end IntersectionDefs

end
-- Tengoku: root names of this library moved to Tengoku.AndersonConjecture so they do not collide with other libraries (generated)
