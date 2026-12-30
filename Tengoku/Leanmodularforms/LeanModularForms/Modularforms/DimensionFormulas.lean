/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Tengoku
public import Tengoku.Leanmodularforms.LeanModularForms.Modularforms.IsCuspForm
public import Tengoku.Leanmodularforms.LeanModularForms.Modularforms.DimGenCongLevels.Basic
public import Tengoku.Leanmodularforms.LeanModularForms.Modularforms.DimGenCongLevels.NormReduction
public import Tengoku.Leanmodularforms.LeanModularForms.Modularforms.DimGenCongLevels.FiniteDimensional
public import Tengoku.Leanmodularforms.LeanModularForms.Modularforms.DimGenCongLevels.NormTransfer

@[expose] public section
namespace Tengoku.Leanmodularforms end Tengoku.Leanmodularforms open Tengoku.Leanmodularforms 
/-!
# Dimension formulas for level-one modular forms

This file is a thin wrapper around mathlib's level-one dimension formula
(`ModularForm.dimension_level_one`) and the related finite-dimensionality results.
Mathlib now states these for the `GL`-side subgroup `𝒮ℒ`; the project still uses the
`SL`-side notation `Γ(1)` extensively, so we transport the rank statements along the
identification `↑Γ(1) = 𝒮ℒ` (`CongruenceSubgroup.Gamma_one_coe_eq_SL`) via
`ModularForm.mcast` / `CuspForm.mcast`-based `LinearEquiv`s.

## Main results

* `modularFormGammaOneEquivSL`, `cuspFormGammaOneEquivSL`: linear equivalences carrying
  the project's `Γ(1)`-indexed spaces to mathlib's `𝒮ℒ`-indexed ones.
* `cuspform_weight_lt_12_zero`, `IsCuspForm_weight_lt_eq_zero`: weight-`< 12` cusp form
  vanishing (used by `Modularforms/ThetaDerivIdentities.lean`,
  `Modularforms/JacobiTheta.lean`).
* `CuspForms_iso_Modforms`: the division-by-`Δ` isomorphism for `Γ(1)`, transported from
  `CuspForm.discriminantEquiv` (used by `Modularforms/JacobiTheta.lean`).
* `weight_four_one_dimensional`, `weight_six_one_dimensional`, `weight_eight_one_dimensional`:
  one-dimensionality of low even-weight spaces (used in `Modularforms/RamanujanIdentities.lean`).
* `dim_gen_cong_levels`: finite-dimensionality for any finite-index congruence subgroup,
  via mathlib's `FiniteDimensional ℂ (ModularForm 𝒮ℒ k)` instance and the norm-reduction
  injection.
-/

open ModularForm hiding E₄ E₆
open EisensteinSeries UpperHalfPlane TopologicalSpace Set MeasureTheory intervalIntegral
  Metric Filter Function Complex MatrixGroups SlashInvariantFormClass ModularFormClass

open scoped Interval Real NNReal ENNReal Topology BigOperators Nat
  Real MatrixGroups CongruenceSubgroup

noncomputable section

/-! ### Transport equivalences between `Γ(1)` and `𝒮ℒ` -/

/-- Linear equivalence between `Γ(1)`-modular forms and `𝒮ℒ`-modular forms, transported via
`ModularForm.mcast` along the equality `↑Γ(1) = 𝒮ℒ`.-/
def _root_.Tengoku.Leanmodularforms.modularFormGammaOneEquivSL (k : ℤ) : ModularForm Γ(1) k ≃ₗ[ℂ] ModularForm 𝒮ℒ k where
  toFun f := ModularForm.mcast rfl f CongruenceSubgroup.Gamma_one_coe_eq_SL.symm
  invFun f := ModularForm.mcast rfl f CongruenceSubgroup.Gamma_one_coe_eq_SL
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/--
@isnad1 id=eq.0h3v.s12.6028d0f3628f from=translated src=- shape=56f53661 vocab=0b3f931e
-/
@[simp] lemma _root_.Tengoku.Leanmodularforms.modularFormGammaOneEquivSL_apply (k : ℤ) (f : ModularForm Γ(1) k) (z : ℍ) :
    modularFormGammaOneEquivSL k f z = f z := rfl

/-- Linear equivalence between `Γ(1)`-cusp forms and `𝒮ℒ`-cusp forms, transported via
`CuspForm.mcast` along the equality `↑Γ(1) = 𝒮ℒ`.-/
def _root_.Tengoku.Leanmodularforms.cuspFormGammaOneEquivSL (k : ℤ) : CuspForm Γ(1) k ≃ₗ[ℂ] CuspForm 𝒮ℒ k where
  toFun f := CuspForm.mcast rfl f CongruenceSubgroup.Gamma_one_coe_eq_SL.symm
  invFun f := CuspForm.mcast rfl f CongruenceSubgroup.Gamma_one_coe_eq_SL
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/--
@isnad1 id=eq.0h3v.s12.9ab9d9b39eed from=translated src=- shape=56f53661 vocab=1951aa9e
-/
@[simp] lemma _root_.Tengoku.Leanmodularforms.cuspFormGammaOneEquivSL_apply (k : ℤ) (f : CuspForm Γ(1) k) (z : ℍ) :
    cuspFormGammaOneEquivSL k f z = f z := rfl

/-! ### Weight-`< 12` cusp forms vanish -/

/-- The space of `Γ(1)` cusp forms of weight `k < 12` has rank zero.
@isnad1 id=eq.1h1v.s9.9b785cd04dc8 from=translated src=- shape=ae105381 vocab=9f22476c
-/
lemma _root_.Tengoku.Leanmodularforms.cuspform_weight_lt_12_zero (k : ℤ) (hk : k < 12) :
    Module.rank ℂ (CuspForm Γ(1) k) = 0 := by
  rw [LinearEquiv.rank_eq (cuspFormGammaOneEquivSL k)]
  exact CuspForm.rank_eq_zero_of_weight_lt_twelve hk

/--
@isnad1 id=eq.2h2v.s9.be8246525654 from=translated src=- shape=71e4b0f6 vocab=e8ba9fe2
-/
lemma _root_.Tengoku.Leanmodularforms.IsCuspForm_weight_lt_eq_zero (k : ℤ) (hk : k < 12) (f : ModularForm Γ(1) k)
    (hf : IsCuspForm Γ(1) k f) : f = 0 := by
  have hfc2 := CuspForm_to_ModularForm_coe _ _ f hf
  ext z
  have hz := congr_fun (congr_arg (fun x ↦ x.1) hfc2) z
  simp only [SlashInvariantForm.toFun_eq_coe, CuspForm.toSlashInvariantForm_coe,
    toSlashInvariantForm_coe] at hz
  rw [zero_apply, ← hz,
    rank_zero_iff_forall_zero.mp (cuspform_weight_lt_12_zero k hk)
      (IsCuspForm_to_CuspForm Γ(1) k f hf)]
  simp only [zero_apply]

/-! ### The `CuspForm Γ(1) k ≃ₗ ModularForm Γ(1) (k-12)` isomorphism -/

/-- Division by the discriminant yields a linear equivalence between `Γ(1)`-cusp forms of
weight `k` and `Γ(1)`-modular forms of weight `k - 12`. This is the project's wrapper around
mathlib's `CuspForm.discriminantEquiv` (stated for `𝒮ℒ`).-/
def _root_.Tengoku.Leanmodularforms.CuspForms_iso_Modforms (k : ℤ) :
    CuspForm Γ(1) k ≃ₗ[ℂ] ModularForm Γ(1) (k - 12) :=
  (cuspFormGammaOneEquivSL k).trans
    (CuspForm.discriminantEquiv.trans (modularFormGammaOneEquivSL (k - 12)).symm)

/-! ### Low even weights are one-dimensional -/

/--
@isnad1 id=eq.0h0v.s9.54322e5bcbaa from=translated src=- shape=3fd5b1ab vocab=f95f73ed
-/
lemma _root_.Tengoku.Leanmodularforms.weight_four_one_dimensional : Module.rank ℂ (ModularForm Γ(1) 4) = 1 := by
  rw [LinearEquiv.rank_eq (modularFormGammaOneEquivSL 4)]
  exact ModularForm.levelOne_weight_four_rank_one

/--
@isnad1 id=eq.0h0v.s9.3f30ef31d7cf from=translated src=- shape=3fd5b1ab vocab=f95f73ed
-/
lemma _root_.Tengoku.Leanmodularforms.weight_six_one_dimensional : Module.rank ℂ (ModularForm Γ(1) 6) = 1 := by
  rw [LinearEquiv.rank_eq (modularFormGammaOneEquivSL 6)]
  exact ModularForm.levelOne_weight_six_rank_one

/-- For even `k` with `3 ≤ k < 12`, the space of `Γ(1)` modular forms of weight `k` is
one-dimensional.
@isnad1 id=eq.3h1v.s9.dbf52ab7180d from=translated src=- shape=b519c52e vocab=9daa0a0a
-/
lemma _root_.Tengoku.Leanmodularforms.weight_eight_one_dimensional (k : ℕ) (hk : 3 ≤ (k : ℤ)) (hk2 : Even k) (hk3 : k < 12) :
    Module.rank ℂ (ModularForm Γ(1) k) = 1 := by
  rw [LinearEquiv.rank_eq (modularFormGammaOneEquivSL (k : ℤ))]
  have hdim := ModularForm.dimension_level_one k hk2
  have hdiv : k / 12 = 0 := Nat.div_eq_zero_iff.mpr (Or.inr hk3)
  by_cases hmod : k ≡ 2 [MOD 12]
  · have hk2' : k = 2 := by
      have h12 : k % 12 = 2 % 12 := hmod
      have hk' : k = k % 12 := (Nat.mod_eq_of_lt hk3).symm
      omega
    omega
  · rw [hdim, ite_eq_right hmod, hdiv]
    norm_cast

/-! ### Finite-dimensionality for arbitrary finite-index congruence subgroups -/
-- Tengoku: root names of this library moved to Tengoku.Leanmodularforms so they do not collide with other libraries (generated)
