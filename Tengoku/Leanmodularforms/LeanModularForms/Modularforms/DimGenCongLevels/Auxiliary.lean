/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module
public import Tengoku

/-!
# Auxiliary lemmas for dimension formulas

This file contains auxiliary material for proving
`SpherePacking/ModularForms/DimensionFormulas.lean:517` (`dim_gen_cong_levels`).

Strategy: reduce finite-dimensionality for a finite-index subgroup `Γ ≤ SL(2,ℤ)` to the level-one
case via the norm map `ModularForm.norm`, and use the `q`-expansion principle at `∞` to construct a
finite-dimensional embedding.
-/

namespace SpherePacking.ModularForms

open scoped Topology Real BigOperators
open UpperHalfPlane ModularForm SlashInvariantFormClass ModularFormClass Filter

noncomputable section

local notation "𝕢" => Function.Periodic.qParam

section Tendsto

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} {h : ℝ} {F : Type*} [FunLike F ℍ ℂ]

end Tendsto

section BigO

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} {h : ℝ} {F : Type*} [FunLike F ℍ ℂ]

end BigO

end

end SpherePacking.ModularForms
