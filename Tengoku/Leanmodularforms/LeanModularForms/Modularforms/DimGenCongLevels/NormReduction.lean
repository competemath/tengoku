/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module
public import Tengoku.Leanmodularforms.LeanModularForms.Modularforms.DimGenCongLevels.FiniteDimensional
public import Tengoku.Leanmodularforms.LeanModularForms.Modularforms.DimGenCongLevels.Auxiliary

/-!
# Norm reduction for `q`-coefficients

This file sets up the group-theoretic data and auxiliary factors used in the norm argument for
`dim_gen_cong_levels`. In particular, it defines the cusp width at `∞` for a finite-index
subgroup and the product `restProd` of the nontrivial slash translates which appears in the
norm formula.

## Main definitions
* `G`: a subgroup of `SL(2, ℤ)` viewed as a subgroup of `GL(2, ℝ)`.
* `Q`: the coset space indexing the factors in the norm product.
* `cuspWidth`: the strict cusp width at `∞`.
* `restProd`: the product of nontrivial slash translates appearing in the norm formula.
-/

namespace SpherePacking.ModularForms.NormReduction

open scoped MatrixGroups
open UpperHalfPlane

noncomputable section
variable {Γ : Subgroup SL(2, ℤ)} {k : ℤ}

/-- View a subgroup `Γ ≤ SL(2,ℤ)` as a subgroup of `GL(2,ℝ)` via the standard coercion.-/
@[expose, reducible] public def G (Γ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ) :=
  (Γ : Subgroup (GL (Fin 2) ℝ))

/-- The quotient indexing the factors in the norm product.-/
@[expose, reducible] public def Q (Γ : Subgroup SL(2, ℤ)) : Type :=
  𝒮ℒ ⧸ ((G Γ).subgroupOf 𝒮ℒ)

/-- The strict width at `∞` for the subgroup `G Γ`.-/
public noncomputable def cuspWidth : ℝ := (G Γ).strictWidthInfty

section BoundedFactors

/-- The product of all nontrivial quotient factors appearing in the norm formula.

This is the product of `SlashInvariantForm.quotientFunc` over `Q Γ`, excluding the identity coset.-/
@[expose] public noncomputable def restProd (Γ : Subgroup SL(2, ℤ))
    [(G Γ).IsFiniteRelIndex 𝒮ℒ] (f : ModularForm (G Γ) k) : ℍ → ℂ := by
  let _ : Fintype (Q Γ) := Fintype.ofFinite (Q Γ)
  let _ : DecidableEq (Q Γ) := Classical.decEq _
  exact (Finset.univ.erase (⟦(1 : 𝒮ℒ)⟧ : Q Γ)).prod fun q ↦
    SlashInvariantForm.quotientFunc (ℋ := 𝒮ℒ) (𝒢 := G Γ) (k := k) f q

end BoundedFactors

end

end SpherePacking.ModularForms.NormReduction
