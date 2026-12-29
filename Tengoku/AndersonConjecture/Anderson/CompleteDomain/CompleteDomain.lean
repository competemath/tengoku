/-
Copyright (c) 2026 FrenzyMath. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tengoku
import Tengoku.AndersonConjecture.Anderson.CompleteDomain.LocalRing

/-!
# The Complete Local Domain T = C[[x,y,z]]/(x^2-yz)

This folder constructs the complete local domain T used in the
main counterexample. T is the quotient of C[[x,y,z]] by the
ideal (x^2-yz). It is a two-dimensional Noetherian complete local
domain with a height-one prime Q = (x,y) that is not principal.
-/

noncomputable section
namespace Tengoku.AndersonConjecture end Tengoku.AndersonConjecture open Tengoku.AndersonConjecture 
open MvPowerSeries in
/-- Q = (x, y)T, the height-1 prime that is not principal.
Here x = image of X 0, y = image of X 1 in T.-/
def _root_.Tengoku.AndersonConjecture.Q : Ideal T :=
  Ideal.span {Ideal.Quotient.mk conj_I (X 0), Ideal.Quotient.mk conj_I (X 1)}

/-- Ring hom from MvPowerSeries (Fin 3) ℂ to PowerSeries ℂ that "projects onto X₂":
    φ(f)(n) = coeff (Finsupp.single 2 n) f.
    This sends X₀ ↦ 0, X₁ ↦ 0, X₂ ↦ X.-/
noncomputable def _root_.Tengoku.AndersonConjecture.phiToPS : MvPowerSeries (Fin 3) ℂ →+* PowerSeries ℂ where
  toFun f := PowerSeries.mk (fun n => MvPowerSeries.coeff (Finsupp.single 2 n) f)
  map_one' := by
    ext n
    simp only [PowerSeries.coeff_mk, MvPowerSeries.coeff_one, Finsupp.single_eq_zero]
    erw [PowerSeries.coeff_one]
  map_mul' f g := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_mk]
    erw [PowerSeries.coeff_mul]
    rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
    congr 1
    ext ⟨a, b⟩
    simp [PowerSeries.coeff_mk]
  map_zero' := by
    ext n
    simp only [PowerSeries.coeff_mk, map_zero]
  map_add' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, map_add]

open MvPowerSeries in
/-- The ideal P = (X₀, X₁) in MvPowerSeries (Fin 3) ℂ.-/
def _root_.Tengoku.AndersonConjecture.P_pre : Ideal (MvPowerSeries (Fin 3) ℂ) :=
  Ideal.span {X 0, X 1}

open MvPowerSeries in
/-- conj_I ≤ P_pre: x²-yz ∈ (X₀, X₁) since x² ∈ (X₀) and yz ∈ (X₁).
@isnad1 id=le.0h0v.s6.e4d5d308a5ce from=translated src=- shape=5a72cefd vocab=66081d61
-/
theorem _root_.Tengoku.AndersonConjecture.conj_I_le_P_pre : conj_I ≤ P_pre := by
  rw [conj_I, Ideal.span_le]
  intro f hf
  simp only [Set.mem_singleton_iff] at hf
  subst hf
  change (X (0 : Fin 3)) ^ 2 - (X 1) * (X 2) ∈ P_pre
  apply Ideal.sub_mem
  · rw [sq]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_iff.mpr (Or.inr rfl)))

open MvPowerSeries in
/-- "Division by X s": shifts the s-index down by 1.-/
def _root_.Tengoku.AndersonConjecture.divX (s : Fin 3) (f : MvPowerSeries (Fin 3) ℂ) : MvPowerSeries (Fin 3) ℂ :=
  fun m => f (m + Finsupp.single s 1)

open MvPowerSeries in
/-- f - X s * divX s f vanishes whenever m s ≥ 1, and equals f(m) when m s = 0.
@isnad1 id=eq.0h3v.s9.f7965b7d7b94 from=translated src=- shape=976b3c38 vocab=9c8b26ba
-/
theorem _root_.Tengoku.AndersonConjecture.coeff_sub_X_mul_divX
    (s : Fin 3) (f : MvPowerSeries (Fin 3) ℂ) (m : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff m (f - X s * divX s f) =
      if m s = 0 then MvPowerSeries.coeff m f else 0 := by
  simp only [map_sub]
  rw [show (X s : MvPowerSeries (Fin 3) ℂ) =
    MvPowerSeries.monomial (R := ℂ) (Finsupp.single s 1) 1
    from rfl]
  rw [MvPowerSeries.coeff_monomial_mul]
  split_ifs with hle hms
  · exfalso
    have := hle s
    simp [Finsupp.single_eq_same] at this
    omega
  · simp only [one_mul]
    simp only [sub_eq_zero]
    change f m = f (m - Finsupp.single s 1 + Finsupp.single s 1)
    rw [tsub_add_cancel_of_le hle]
  · simp
  · exfalso
    apply hle
    intro i
    simp only [Finsupp.single_apply]
    split_ifs with heq
    · subst heq
      omega
    · exact Nat.zero_le _

open MvPowerSeries in
/-- ker phiToPS = P_pre.
@isnad1 id=eq.0h0v.s5.28fff0bdfe1f from=translated src=- shape=0ab75d60 vocab=3ce790f9
-/
theorem _root_.Tengoku.AndersonConjecture.ker_phiToPS_eq : RingHom.ker phiToPS = P_pre := by
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    have hcoeff : ∀ n, MvPowerSeries.coeff (Finsupp.single 2 n) f = 0 := by
      intro n
      have h1 : PowerSeries.coeff n (phiToPS f) = 0 := by
        rw [hf, map_zero]
      simp only [phiToPS, PowerSeries.coeff_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk] at h1
      exact h1
    -- Decompose f = X₀ * g₀ + X₁ * g₁ via successive division
    set g₀ := divX 0 f with hg₀_def
    set f' := f - X 0 * g₀ with hf'_def
    set g₁ := divX 1 f' with hg₁_def
    set f'' := f' - X 1 * g₁ with hf''_def
    have hf''_zero : f'' = 0 := by
      ext m
      rw [map_zero]
      rw [hf''_def, coeff_sub_X_mul_divX]
      split_ifs with h1
      · rw [hf'_def, coeff_sub_X_mul_divX]
        split_ifs with h0
        · have hm_eq : m = Finsupp.single 2 (m 2) := by
            ext i
            fin_cases i <;> simp [*]
          rw [hm_eq]
          exact hcoeff (m 2)
        · rfl
      · rfl
    have hdecomp : f = X 0 * g₀ + X 1 * g₁ := by
      have hf'eq : f' = X 1 * g₁ := by
        rw [hf''_def] at hf''_zero
        exact sub_eq_zero.mp hf''_zero
      have hfeq : f = X 0 * g₀ + f' := by rw [hf'_def]
                                          abel
      rw [hf'eq] at hfeq
      exact hfeq
    rw [hdecomp]
    apply Ideal.add_mem
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span
        (Set.mem_insert_iff.mpr (Or.inr rfl)))
  · rw [P_pre, Ideal.span_le]
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rw [SetLike.mem_coe, RingHom.mem_ker]
    ext n
    change PowerSeries.coeff n (phiToPS f) = PowerSeries.coeff n 0
    simp only [map_zero, phiToPS, PowerSeries.coeff_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk]
    cases hf with
    | inl h =>
      subst h
      simp only [MvPowerSeries.coeff_X]
      split_ifs with heq
      · exfalso
        have := DFunLike.congr_fun heq (0 : Fin 3)
        simp at this
      · rfl
    | inr h =>
      subst h
      simp only [MvPowerSeries.coeff_X]
      split_ifs with heq
      · exfalso
        have := DFunLike.congr_fun heq (1 : Fin 3)
        simp at this
      · rfl

open MvPowerSeries in
/-- P_pre is prime because ker phiToPS = P_pre and PowerSeries ℂ is a domain.
@isnad1 id=isprime.0h0v.s4.ae2108d96d09 from=translated src=- shape=6cb9e56d vocab=2fc86d25
-/
instance _root_.Tengoku.AndersonConjecture.P_pre_isPrime : P_pre.IsPrime := by
  rw [← ker_phiToPS_eq]
  exact RingHom.ker_isPrime phiToPS

open MvPowerSeries in
/-- Q = Ideal.map (mk conj_I) P_pre.
@isnad1 id=eq.0h0v.s7.d086fdd219a1 from=translated src=- shape=f5757cd1 vocab=59e6bc01
-/
theorem _root_.Tengoku.AndersonConjecture.Q_eq_map_P_pre :
    Q = Ideal.map (Ideal.Quotient.mk conj_I) P_pre := by
  simp only [Q, P_pre, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]

/--
@isnad1 id=isprime.0h0v.s4.66dc77ed14e3 from=translated src=- shape=25b03439 vocab=e03faf00
-/
theorem _root_.Tengoku.AndersonConjecture.Q_isPrime : Q.IsPrime := by
  rw [Q_eq_map_P_pre]
  exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by
       rw [Ideal.mk_ker]
       exact conj_I_le_P_pre)

open MvPowerSeries in
noncomputable def _root_.Tengoku.AndersonConjecture.negSubst_map : Fin 2 → MvPowerSeries (Fin 2) ℂ :=
  fun i => -(X i)

/--
@isnad1 id=hassubst.0h0v.s4.7d356f8aa082 from=translated src=- shape=434a9ff5 vocab=39309a77
-/
lemma _root_.Tengoku.AndersonConjecture.negSubst_hasSubst : MvPowerSeries.HasSubst negSubst_map := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro s
  simp [negSubst_map, MvPowerSeries.constantCoeff_X]

noncomputable def _root_.Tengoku.AndersonConjecture.negSubst :
    MvPowerSeries (Fin 2) ℂ →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ :=
  MvPowerSeries.substAlgHom negSubst_hasSubst

open MvPowerSeries in
/--
@isnad1 id=eq.0h1v.s8.c679dce096f0 from=translated src=- shape=a60fffee vocab=87340d20
-/
lemma _root_.Tengoku.AndersonConjecture.negSubst_X (i : Fin 2) : negSubst (X i) = -(X i) := by
  change MvPowerSeries.substAlgHom negSubst_hasSubst (X i) = -(X i)
  rw [MvPowerSeries.substAlgHom_X]
  rfl

open MvPowerSeries in
/--
@isnad1 id=eq.0h1v.s7.691d7052f8c8 from=translated src=- shape=a2773449 vocab=b0ed9cbc
-/
lemma _root_.Tengoku.AndersonConjecture.negSubst_ψ_map (i : Fin 3) : negSubst (ψ_map i) = ψ_map i := by
  fin_cases i
  · change negSubst (X 0 * X 1) = X 0 * X 1
    rw [map_mul, negSubst_X, negSubst_X, neg_mul_neg]
  · change negSubst ((X 0) ^ 2) = (X 0) ^ 2
    rw [map_pow, negSubst_X, neg_sq]
  · change negSubst ((X 1) ^ 2) = (X 1) ^ 2
    rw [map_pow, negSubst_X, neg_sq]

open MvPowerSeries in
/--
@isnad1 id=eq.0h1v.s8.319dd796e282 from=translated src=- shape=0a1ded2e vocab=072161bf
-/
lemma _root_.Tengoku.AndersonConjecture.negSubst_comp_ψ_hom (f : MvPowerSeries (Fin 3) ℂ) :
    negSubst (ψ_hom f) = ψ_hom f := by
  have h1 : negSubst (ψ_hom f) =
      MvPowerSeries.subst (fun s => MvPowerSeries.subst negSubst_map (ψ_map s)) f := by
    rw [show ψ_hom f = MvPowerSeries.subst ψ_map f from by
      rw [ψ_hom, MvPowerSeries.coe_substAlgHom]]
    rw [show (negSubst : MvPowerSeries (Fin 2) ℂ → _) = MvPowerSeries.subst negSubst_map from by
      rw [show (negSubst : MvPowerSeries (Fin 2) ℂ →ₐ[ℂ] _) =
        MvPowerSeries.substAlgHom negSubst_hasSubst from rfl, MvPowerSeries.coe_substAlgHom]]
    rw [MvPowerSeries.subst_comp_subst_apply ψ_hasSubst negSubst_hasSubst]
  rw [h1]
  have heq : (fun s => MvPowerSeries.subst negSubst_map (ψ_map s)) = ψ_map := by
    funext s
    have : MvPowerSeries.subst negSubst_map (ψ_map s) = negSubst (ψ_map s) := by
      change _ = MvPowerSeries.substAlgHom negSubst_hasSubst (ψ_map s)
      rw [MvPowerSeries.coe_substAlgHom]
    rw [this, negSubst_ψ_map]
  rw [heq, show MvPowerSeries.subst ψ_map f = ψ_hom f from by
    rw [ψ_hom, MvPowerSeries.coe_substAlgHom]]

open MvPowerSeries in
/--
@isnad1 id=eq.0h1v.s6.364f517c574e from=translated src=- shape=bb42872d vocab=35826984
-/
lemma _root_.Tengoku.AndersonConjecture.negSubst_map_eq (s : Fin 2) :
    negSubst_map s = ((-1 : ℂ) • MvPowerSeries.X s : MvPowerSeries (Fin 2) ℂ) := by
  simp [negSubst_map]

/--
@isnad1 id=eq.1h2v.s7.584561a4a247 from=translated src=- shape=384e43f6 vocab=3ec44eda
-/
lemma Finsupp.sum_fin2
    (m : Fin 2 →₀ ℕ) (f : Fin 2 → ℕ → ℕ) (hf : ∀ i, f i 0 = 0) :
    m.sum f = f 0 (m 0) + f 1 (m 1) := by
  rw [Finsupp.sum]
  refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun i hi => by
    simp only [Finsupp.mem_support_iff, ne_eq, not_not, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at hi
    rw [hi]
    exact hf i) (fun _ _ => rfl)
  |>.trans ?_
  simp [Finset.univ_fin2]

open MvPowerSeries in
/--
@isnad1 id=eq.0h2v.s9.87338228a337 from=translated src=- shape=eba3ca12 vocab=dde4ebd8
-/
lemma _root_.Tengoku.AndersonConjecture.coeff_negSubst (g : MvPowerSeries (Fin 2) ℂ) (m : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff m (negSubst g) = (-1) ^ (m 0 + m 1) * MvPowerSeries.coeff m g := by
  have hns : negSubst g = MvPowerSeries.subst negSubst_map g := by
    rw [negSubst, MvPowerSeries.coe_substAlgHom]
  rw [hns, MvPowerSeries.coeff_subst negSubst_hasSubst]
  have hprod : ∀ d : Fin 2 →₀ ℕ, d.prod (fun s n => (negSubst_map s) ^ n) =
      MvPowerSeries.monomial d ((-1 : ℂ) ^ (d.sum fun _ n => n)) := by
    intro d
    rw [Finsupp.prod_congr (g2 := fun s n => ((-1 : ℂ) • MvPowerSeries.X s) ^ n)
      (fun s _ => by rw [negSubst_map_eq])]
    exact (MvPowerSeries.monomial_smul_const d (-1)).symm
  simp_rw [hprod, MvPowerSeries.coeff_monomial, smul_eq_mul]
  rw [finsum_eq_single _ m]
  · simp only [ite_true]
    have hsum : m.sum (fun (_ : Fin 2) (n : ℕ) => n) = m 0 + m 1 := by
      rw [Finsupp.sum]
      exact Finset.sum_subset (Finset.subset_univ _)
        (fun i _ hi => by
           simp only [Finsupp.mem_support_iff, ne_eq, not_not] at hi
           exact hi)
        |>.trans (by simp [Finset.univ_fin2])
    rw [hsum]
    ring
  · intro d hd
    simp only [ite_eq_right (Ne.symm hd), mul_zero]

open MvPowerSeries in
/--
@isnad1 id=le.0h0v.s7.29ce8082c4b3 from=translated src=- shape=228d301a vocab=342a2630
-/
lemma _root_.Tengoku.AndersonConjecture.Q_le_maximalIdeal : Q ≤ IsLocalRing.maximalIdeal T :=
  IsLocalRing.le_maximalIdeal Q_isPrime.ne_top

open MvPowerSeries in
/--
@isnad1 id=not.0h0v.s9.6f08f6b45f1d from=translated src=- shape=d97f4295 vocab=2ded5d8e
-/
lemma _root_.Tengoku.AndersonConjecture.mk_X2_not_mem_Q :
    (Ideal.Quotient.mk conj_I (X (2 : Fin 3)) : T) ∉ Q := by
  rw [Q_eq_map_P_pre]
  intro hmem
  rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem
  obtain ⟨f, hf_mem, hf_eq⟩ := hmem
  have hfX2 : f - X 2 ∈ conj_I := Ideal.Quotient.eq.mp hf_eq
  have hX2_P : X (2 : Fin 3) ∈ P_pre := by
    have h := P_pre.sub_mem hf_mem (conj_I_le_P_pre hfX2)
    rwa [show f - (f - X 2) = X 2 from by ring] at h
  rw [← ker_phiToPS_eq, RingHom.mem_ker] at hX2_P
  have : phiToPS (X 2) ≠ 0 := by
    intro h
    have h1 := congr_arg (PowerSeries.coeff 1) h
    simp only [map_zero] at h1
    change (phiToPS (X 2)).coeff 1 = 0 at h1
    simp only [phiToPS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      PowerSeries.coeff_mk] at h1
    rw [MvPowerSeries.coeff_X] at h1
    simp at h1
  exact this hX2_P

end
-- Tengoku: root names of this library moved to Tengoku.AndersonConjecture so they do not collide with other libraries (generated)
