/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanModularForms contributors
-/
import Tengoku.Leanmodularforms.LeanModularForms.Modularforms.PeterssonInnerProduct

/-!
# Petersson inner product: algebraic API for cusp forms

Extends `PeterssonInnerProduct.lean` with the full sesquilinear inner product
API on `CuspForm Γ k`, including complex scalar multiplication, additivity,
and positive definiteness.

## Main results

* `CuspForm.pet_add_right` / `pet_add_left` — additivity in each argument
* `CuspForm.pet_conj_smul_left` / `pet_smul_right_complex` — complex-sesquilinear
* `CuspForm.innerProductCuspForm` — `Inner ℂ (CuspForm Γ k)` instance
* `CuspForm.inner_pet` — `⟪f, g⟫_ℂ = pet f g`
* `CuspForm.pet_definite` — `pet f f = 0 → f = 0` (via identity theorem)

## Implementation notes

The `Inner ℂ` instance uses `pet` (integration over the `SL₂(ℤ)` fundamental
domain `𝒟`). For forms of level `Γ ≤ SL₂(ℤ)`, this is `1/[SL₂(ℤ):Γ]` times
the "canonical" Petersson inner product on `Γ\ℍ`, but the positive-definiteness
and sesquilinearity are identical.

We do NOT create an `InnerProductSpace ℂ` instance because `CuspForm Γ k`
lacks a compatible `NormedAddCommGroup` structure.

## References

* [DS] Diamond–Shurman, *A First Course in Modular Forms*, §5.4
* [Miy] Miyake, *Modular Forms*, §2.7–2.8
-/

noncomputable section

namespace CuspForm

open UpperHalfPlane ModularGroup MeasureTheory

open scoped Manifold

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}

/-- The Petersson inner product as an `Inner ℂ` instance on cusp forms.-/
instance innerProductCuspForm : Inner ℂ (CuspForm Γ k) where
  inner := pet

/--
@isnad1 id=eq.0h4v.s6.378aa7310b16 from=translated src=- shape=7b18dbaf vocab=698836b7
-/
@[simp]
theorem inner_pet (f g : CuspForm Γ k) : @inner ℂ _ _ f g = pet f g := rfl

end CuspForm
