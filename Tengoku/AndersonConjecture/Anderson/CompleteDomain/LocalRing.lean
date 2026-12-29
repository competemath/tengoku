/-
Copyright (c) 2026 FrenzyMath. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tengoku
import Tengoku.AndersonConjecture.Anderson.CompleteDomain.Domain

/-!
# The Complete Domain T -- Local Ring Properties

T = C[[x,y,z]]/(x^2 - yz) is a Noetherian complete local domain
whose residue field has the cardinality of C.
-/

noncomputable section
namespace Tengoku.AndersonConjecture end Tengoku.AndersonConjecture open Tengoku.AndersonConjecture 
-- T is local since it's a quotient of a local ring by a proper ideal
instance _root_.Tengoku.AndersonConjecture.T_isLocalRing : IsLocalRing T := by
  have : Nontrivial T := Ideal.Quotient.nontrivial_iff.mpr conj_I_ne_top
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk conj_I) Ideal.Quotient.mk_surjective

lemma Finsupp.cons_add' {n : ℕ} {a b : ℕ} {s t : Fin n →₀ ℕ} :
    Finsupp.cons (a + b) (s + t) = Finsupp.cons a s + Finsupp.cons b t := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Finsupp.cons_zero]
  · simp [Finsupp.cons_succ]

lemma Finsupp.tail_add' {n : ℕ} (s t : Fin (n + 1) →₀ ℕ) :
    Finsupp.tail (s + t) = Finsupp.tail s + Finsupp.tail t := by
  ext i
  simp [Finsupp.tail_apply, add_apply]

lemma Finsupp.add_cons_zero {n : ℕ} (s t : Fin (n + 1) →₀ ℕ) :
    (s + t) 0 = s 0 + t 0 := by simp [add_apply]

noncomputable def _root_.Tengoku.AndersonConjecture.mvPowerSeriesFin0RingEquiv (R : Type*) [CommSemiring R] :
    MvPowerSeries (Fin 0) R ≃+* R where
  toFun := MvPowerSeries.constantCoeff
  invFun := MvPowerSeries.C
  left_inv f := by
    have huniq : ∀ (m : Fin 0 →₀ ℕ), m = 0 := fun m => by ext i
                                                          exact Fin.elim0 i
    ext m
    simp [huniq m, MvPowerSeries.coeff_C]
  right_inv r := MvPowerSeries.constantCoeff_C r
  map_mul' := map_mul _
  map_add' := map_add _

section MvPowerSeriesFinSuccEquiv

variable {n : ℕ} {R : Type*} [CommSemiring R]

lemma _root_.Tengoku.AndersonConjecture.fin1_finsupp_eq {u : Fin 1 →₀ ℕ} : u = Finsupp.single 0 (u 0) := by
  refine Finsupp.ext_iff.mpr (fun i => ?_)
  have : i = (0 : Fin 1) := Subsingleton.elim i 0
  subst this
  simp [Finsupp.single_eq_same]

end MvPowerSeriesFinSuccEquiv

section AdicComplete

open MvPowerSeries Finset Finsupp

abbrev _root_.Tengoku.AndersonConjecture.M_PS := IsLocalRing.maximalIdeal (MvPowerSeries (Fin 3) ℂ)

abbrev _root_.Tengoku.AndersonConjecture.tdeg (d : Fin 3 →₀ ℕ) : ℕ := d.sum fun _ k => k

lemma _root_.Tengoku.AndersonConjecture.tdeg_add (a b : Fin 3 →₀ ℕ) :
    tdeg (a + b) = tdeg a + tdeg b := by
  simp [tdeg, Finsupp.sum_add_index']

lemma _root_.Tengoku.AndersonConjecture.constantCoeff_eq_zero_of_mem_M_PS
    {m : MvPowerSeries (Fin 3) ℂ}
    (hm : m ∈ M_PS) :
    MvPowerSeries.constantCoeff (σ := Fin 3) (R := ℂ) m = 0 := by
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff] at hm
  by_contra h
  exact hm (IsUnit.mk0 _ h)

-- If f ∈ M_PS^n then all coefficients at degree < n vanish

end AdicComplete

open MvPowerSeries in
lemma _root_.Tengoku.AndersonConjecture.gen_mem_maximalIdeal :
    (X 0 : MvPowerSeries (Fin 3) ℂ) ^ 2 - X 1 * X 2 ∈
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin 3) ℂ) := by
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    MvPowerSeries.isUnit_iff_constantCoeff]
  simp [map_sub, map_pow, map_mul, constantCoeff_X]

-- Injectivity of ℂ → MvPowerSeries → T: gen has zero constant term
open MvPowerSeries in
lemma _root_.Tengoku.AndersonConjecture.cToT_injective : Function.Injective
    ((Ideal.Quotient.mk conj_I).comp (MvPowerSeries.C (σ := Fin 3) (R := ℂ))) := by
  intro a b hab
  simp only [RingHom.comp_apply] at hab
  have hmem : C (σ := Fin 3) a - C (σ := Fin 3) b ∈ conj_I := Ideal.Quotient.eq.mp hab
  rw [← map_sub, conj_I, Ideal.mem_span_singleton] at hmem
  obtain ⟨q, hq⟩ := hmem
  have h1 := congr_arg (constantCoeff (σ := Fin 3) (R := ℂ)) hq
  simp only [MvPowerSeries.constantCoeff_C, map_mul, map_sub, map_pow,
    constantCoeff_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_zero, zero_mul] at h1
  exact sub_eq_zero.mp h1

-- |Fin 3 →₀ ℕ| = ℵ₀ and |ℂ| = continuum, so |(Fin 3 →₀ ℕ) → ℂ| = |ℂ|
lemma _root_.Tengoku.AndersonConjecture.mvPS_card_eq : Cardinal.mk (MvPowerSeries (Fin 3) ℂ) = Cardinal.mk ℂ := by
  change Cardinal.mk ((Fin 3 →₀ ℕ) → ℂ) = Cardinal.mk ℂ
  rw [Cardinal.mk_arrow]
  simp only [Cardinal.lift_id]
  rw [Cardinal.mk_complex]
  rw [le_antisymm Cardinal.mk_le_aleph0 (Cardinal.aleph0_le_mk_iff.mpr (Infinite.of_injective
    (fun n => Finsupp.single (0 : Fin 3) n) (Finsupp.single_injective _)))]
  exact Cardinal.continuum_power_aleph0

/-- |T| = |ℂ| (a power series ring over ℂ in finitely many vars has cardinality |ℂ|).-/
theorem _root_.Tengoku.AndersonConjecture.T_card_eq : Cardinal.mk T = Cardinal.mk ℂ :=
  le_antisymm
    ((Cardinal.mk_le_of_surjective Ideal.Quotient.mk_surjective).trans mvPS_card_eq.le)
    (Cardinal.mk_le_of_injective cToT_injective)

-- If mk(g) is a unit in T, then constantCoeff g is a unit in ℂ
lemma _root_.Tengoku.AndersonConjecture.unit_of_mk_unit_T (g : MvPowerSeries (Fin 3) ℂ)
    (h : IsUnit (Ideal.Quotient.mk conj_I g)) : IsUnit (MvPowerSeries.constantCoeff g) := by
  obtain ⟨⟨u, v, huv, hvu⟩, hu⟩ := h
  obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective v
  have h1 : g * f₁ - 1 ∈ conj_I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one]
    exact sub_eq_zero.mpr (hu ▸ huv)
  have hcc_I : ∀ x ∈ conj_I, MvPowerSeries.constantCoeff (σ := Fin 3) (R := ℂ) x = 0 := by
    intro x hx
    rw [conj_I, Ideal.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    simp [map_mul, map_sub, map_pow, MvPowerSeries.constantCoeff_X]
  have hcc := hcc_I _ h1
  simp only [map_sub, map_mul, map_one] at hcc
  exact IsUnit.of_mul_eq_one (MvPowerSeries.constantCoeff f₁) (sub_eq_zero.mp hcc)

open MvPowerSeries in
lemma _root_.Tengoku.AndersonConjecture.mk_sub_C_mem_maxIdeal_T (f : MvPowerSeries (Fin 3) ℂ) :
    Ideal.Quotient.mk conj_I (f - MvPowerSeries.C (σ := Fin 3) (constantCoeff f)) ∈
    IsLocalRing.maximalIdeal T := by
  rw [IsLocalRing.mem_maximalIdeal]
  intro hu
  have hcc := unit_of_mk_unit_T _ hu
  have : constantCoeff (f - MvPowerSeries.C (σ := Fin 3) (constantCoeff f)) = 0 := by
    simp [map_sub, MvPowerSeries.constantCoeff_C]
  rw [this] at hcc
  exact (not_isUnit_zero hcc).elim

-- The composite ℂ →[C] MvPowerSeries →[mk] T →[residue] T/M
open MvPowerSeries in
noncomputable def _root_.Tengoku.AndersonConjecture.cToResT : ℂ →+* IsLocalRing.ResidueField T :=
  (IsLocalRing.residue T).comp ((Ideal.Quotient.mk conj_I).comp (C (σ := Fin 3)))

-- Surjectivity: every class in T/M has a constant representative
open MvPowerSeries in
lemma _root_.Tengoku.AndersonConjecture.cToResT_surjective : Function.Surjective cToResT := by
  intro x
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective t
  use constantCoeff f
  change (Ideal.Quotient.mk (IsLocalRing.maximalIdeal T))
      ((Ideal.Quotient.mk conj_I) (C (constantCoeff f))) =
    (Ideal.Quotient.mk (IsLocalRing.maximalIdeal T))
      ((Ideal.Quotient.mk conj_I) f)
  rw [Ideal.Quotient.eq, ← map_sub]
  have : C (σ := Fin 3) (constantCoeff f) - f = -(f - C (constantCoeff f)) := by ring
  rw [this, map_neg]
  exact neg_mem (mk_sub_C_mem_maxIdeal_T f)

-- Injectivity: distinct constants map to distinct residue classes
open MvPowerSeries in
lemma _root_.Tengoku.AndersonConjecture.cToResT_injective : Function.Injective cToResT := by
  intro a b hab
  by_contra h
  change (Ideal.Quotient.mk (IsLocalRing.maximalIdeal T))
      ((Ideal.Quotient.mk conj_I) (C (σ := Fin 3) a)) =
    (Ideal.Quotient.mk (IsLocalRing.maximalIdeal T))
      ((Ideal.Quotient.mk conj_I) (C (σ := Fin 3) b)) at hab
  rw [Ideal.Quotient.eq, ← map_sub, ← map_sub] at hab
  rw [IsLocalRing.mem_maximalIdeal] at hab
  apply hab
  apply (Ideal.Quotient.mk conj_I).isUnit_map
  rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_C]
  exact IsUnit.mk0 _ (sub_ne_zero.mpr h)

/-- |T/M| = |ℂ| (the residue field is ℂ).-/
theorem _root_.Tengoku.AndersonConjecture.T_residueField_card :
    Cardinal.mk (IsLocalRing.ResidueField T) = Cardinal.mk ℂ :=
  le_antisymm
    (Cardinal.mk_le_of_surjective cToResT_surjective)
    (Cardinal.mk_le_of_injective cToResT_injective)
-- Tengoku: root names of this library moved to Tengoku.AndersonConjecture so they do not collide with other libraries (generated)
