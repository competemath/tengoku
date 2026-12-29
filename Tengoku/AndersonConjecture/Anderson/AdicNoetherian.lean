/-
Copyright (c) 2026 FrenzyMath. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tengoku
import Tengoku.AndersonConjecture.Anderson.AdicKerEval

/-!
# Adic Completion of a Noetherian Local Ring is Noetherian

For a Noetherian local ring (R, M), the M-adic completion R-hat
is Noetherian. The key facts are that R-hat / M-hat^n is
isomorphic to R / M^n for each n, and that the completion is
M-adically complete, so the Noetherian property lifts by
successive approximation (Atiyah--Macdonald, Prop. 10.11).
-/
namespace Tengoku.AndersonConjecture end Tengoku.AndersonConjecture open Tengoku.AndersonConjecture
open AdicCompletion

open scoped Pointwise

variable {R : Type*} [CommRing R]

/-! ### Part 1: ker(evalₐ I n) = (map f I)ⁿ -/

section KernelEvalₐ

variable (I : Ideal R)

/-- `(map f I)ⁿ ⊆ ker(evalₐ I n)`: elements from I^n evaluate to zero.
@isnad1 id=le.0h3v.s9.a43bc9a55816 from=translated src=- shape=b8df0317 vocab=e4828b68
-/
lemma _root_.Tengoku.AndersonConjecture.map_pow_le_ker_evalₐ (n : ℕ) :
    Ideal.map (algebraMap R (AdicCompletion I R)) (I ^ n) ≤
    RingHom.ker (AdicCompletion.evalₐ I n).toRingHom := by
  rw [Ideal.map_le_iff_le_comap]
  intro r hr
  simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  change (evalₐ I n) (of I R r) = 0
  rw [evalₐ_of]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hr

/-- `ker(evalₐ M n) = M̂ⁿ` for Noetherian local R.
@isnad1 id=eq.0h2v.s10.a3343c07084d from=translated src=- shape=e0616c15 vocab=f8a5707f
-/
lemma _root_.Tengoku.AndersonConjecture.ker_evalₐ_eq [IsLocalRing R] [IsNoetherianRing R] (n : ℕ) :
    RingHom.ker (evalₐ (IsLocalRing.maximalIdeal R) n).toRingHom =
    Ideal.map (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R))
      (IsLocalRing.maximalIdeal R) ^ n := by
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hx
    exact mem_map_pow_of_evalₐ_eq_zero R n x hx
  · rw [← Ideal.map_pow]
    exact map_pow_le_ker_evalₐ (IsLocalRing.maximalIdeal R) n

/-- Evaluations are stable along Cauchy sequences.
@isnad1 id=eq.2h5v.s11.859cec5d2259 from=translated src=- shape=0e24e663 vocab=e85eb6d9
-/
lemma _root_.Tengoku.AndersonConjecture.eval_cauchy_stable (f : ℕ → AdicCompletion I R)
    (hf : ∀ {m n : ℕ}, m ≤ n →
      SModEq (I ^ m • (⊤ : Submodule R (AdicCompletion I R))) (f m) (f n))
    {k n : ℕ} (hkn : k ≤ n) :
    evalₐ I k (f n) = evalₐ I k (f k) := by
  have hmem := hf hkn
  rw [SModEq.sub_mem, Ideal.smul_top_eq_map] at hmem
  have := map_pow_le_ker_evalₐ I k hmem
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub, sub_eq_zero] at this
  exact this.symm

/-- `factorPow ∘ evalₐ n = evalₐ m` for m ≤ n.
@isnad1 id=eq.1h5v.s11.b28f3d5ba92d from=translated src=- shape=576c93d7 vocab=a954745f
-/
lemma _root_.Tengoku.AndersonConjecture.factorPow_comp_evalₐ_noeth {m n : ℕ} (hmn : m ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hmn (evalₐ I n x) = evalₐ I m x := by
  apply induction_on I R
    (p := fun x => Ideal.Quotient.factorPow I hmn (evalₐ I n x) = evalₐ I m x) x
  intro a
  simp only [evalₐ_mk]
  have hfactor : Ideal.Quotient.factorPow I hmn (Ideal.Quotient.mk (I ^ n) (a.1 n)) =
      Ideal.Quotient.mk (I ^ m) (a.1 n) := by
    unfold Ideal.Quotient.factorPow
    simp [Ideal.Quotient.factor_mk]
  rw [hfactor]
  have hcauchy := a.2 hmn
  rw [SModEq.sub_mem] at hcauchy
  have hmem : a.1 m - a.1 n ∈ (I ^ m : Ideal R) := by
    rwa [show I ^ m • (⊤ : Submodule R R) = (I ^ m : Ideal R) by
           ext
           simp] at hcauchy
  rw [Ideal.Quotient.eq]
  rwa [show a.1 n - a.1 m = -(a.1 m - a.1 n) from by ring, neg_mem_iff]

end KernelEvalₐ

/-! ### Part 2: R̂/M̂ⁿ ≅ R/Mⁿ -/

section QuotientIso

variable [IsLocalRing R] [IsNoetherianRing R]

/-- `R̂ / M̂ⁿ ≅ R / Mⁿ` as rings.-/
noncomputable def _root_.Tengoku.AndersonConjecture.quotientPowEquiv (n : ℕ) :
    AdicCompletion (IsLocalRing.maximalIdeal R) R ⧸
      (Ideal.map (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R))
        (IsLocalRing.maximalIdeal R)) ^ n ≃+*
    R ⧸ (IsLocalRing.maximalIdeal R) ^ n := by
  have hker := ker_evalₐ_eq (R := R) n
  have hsurj := surjective_evalₐ (IsLocalRing.maximalIdeal R) n
  exact (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective hsurj)

end QuotientIso

/-! ### Part 3: IsPrecomplete M (AdicCompletion M R) -/

section Precomplete

variable [IsLocalRing R] [IsNoetherianRing R]

end Precomplete

/-! ### Part 4: Main theorem — IsNoetherianRing R̂ -/

section Main

variable (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

omit [IsLocalRing R] [IsNoetherianRing R] in
/-- Generic helper: build a recursive sequence with proof-carrying data.
This is a standalone `def` so its elaboration budget is independent.-/
noncomputable def _root_.Tengoku.AndersonConjecture.buildSeq {α : Type*} {P : ℕ → α → Prop}
    (base : { a // P 0 a })
    (step : ∀ K, { a // P K a } → { a // P (K + 1) a }) :
    ∀ K, { a // P K a } :=
  fun K => Nat.rec base (fun K prev => step K prev) K

omit [IsLocalRing R] [IsNoetherianRing R] in
/-- Auxiliary: lift elements of Mi^K • FN(n0) to I₀ with evalₐ compatibility.
@isnad1 id=ex.3h8v.s12.f50cc2261429 from=translated src=- shape=96469a2e vocab=9a10ac24
-/
lemma _root_.Tengoku.AndersonConjecture.smul_lift_of_filtration
    (Mi : Ideal R)
    (n0 K : ℕ)
    (FN_n0 : Ideal R)
    (S_F : Finset R) (hS_F : Ideal.span ↑S_F = FN_n0)
    (I₀ : Ideal (AdicCompletion Mi R))
    (hlift_span : ∀ t : R, t ∈ (Ideal.span ↑S_F : Ideal R) →
        ∃ δ : AdicCompletion Mi R, δ ∈ I₀ ∧
        evalₐ Mi (n0 + 1) δ = Ideal.Quotient.mk (Mi ^ (n0 + 1)) t)
    (r' : R) (hr' : r' ∈ (Mi ^ K • (FN_n0 : Submodule R R) : Submodule R R)) :
    ∃ δ : AdicCompletion Mi R, δ ∈ I₀ ∧
      evalₐ Mi (n0 + K + 1) δ =
      Ideal.Quotient.mk (Mi ^ (n0 + K + 1)) r' := by
  refine Submodule.smul_induction_on hr' ?_ ?_
  · intro m hm s hs
    have hs_span : s ∈ (Ideal.span ↑S_F : Ideal R) :=
      hS_F ▸ hs
    obtain ⟨δ_s, hδ_s_I, hδ_s_eq⟩ := hlift_span s hs_span
    refine ⟨of Mi R m * δ_s, I₀.mul_mem_left _ hδ_s_I, ?_⟩
    rw [map_mul, evalₐ_of]
    have hdiff_ker : evalₐ Mi (n0 + K + 1) δ_s -
        Ideal.Quotient.mk (Mi ^ (n0 + K + 1)) s ∈
        RingHom.ker (Ideal.Quotient.factor
          (Ideal.pow_le_pow_right (show n0 + 1 ≤ n0 + K + 1 by omega))) := by
      rw [RingHom.mem_ker, map_sub,
        show Ideal.Quotient.factor _ (evalₐ Mi (n0 + K + 1) δ_s) =
          evalₐ Mi (n0 + 1) δ_s from factorPow_comp_evalₐ_noeth Mi (by omega) δ_s,
        hδ_s_eq, Ideal.Quotient.factor_mk, sub_self]
    rw [Ideal.Quotient.factor_ker] at hdiff_ker
    have hmk_kills : Ideal.Quotient.mk (Mi ^ (n0 + K + 1)) m *
        (evalₐ Mi (n0 + K + 1) δ_s -
          Ideal.Quotient.mk (Mi ^ (n0 + K + 1)) s) = 0 := by
      obtain ⟨q, hq_mem, hq_eq⟩ := (Ideal.mem_map_iff_of_surjective _
        Ideal.Quotient.mk_surjective).mp hdiff_ker
      rw [← hq_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_le_pow_right (by omega)
        (show m * q ∈ Mi ^ (K + (n0 + 1)) by
           rw [pow_add]
           exact Ideal.mul_mem_mul hm hq_mem)
    rw [mul_sub] at hmk_kills
    rw [sub_eq_zero.mp hmk_kills, show m • s = m * s from rfl, ← map_mul]
  · intro a b ⟨δa, hδaI, hδaeq⟩ ⟨δb, hδbI, hδbeq⟩
    exact ⟨δa + δb, I₀.add_mem hδaI hδbI, by rw [map_add, hδaeq, hδbeq, map_add]⟩

omit [IsLocalRing R] [IsNoetherianRing R] in
/-- Auxiliary: per-generator coefficient decomposition for r' ∈ Mi^K • FN_n0.
@isnad1 id=ex.4h9v.s12.da4a0d99bea4 from=translated src=- shape=4f1c86db vocab=81acace4
-/
lemma _root_.Tengoku.AndersonConjecture.coeff_decomp_of_smul
    (Mi : Ideal R)
    (n0 K : ℕ)
    (FN_n0 : Ideal R)
    (S_F : Finset R) (hS_F : Ideal.span ↑S_F = FN_n0)
    (genS : Finset (AdicCompletion Mi R))
    (I₀ : Ideal (AdicCompletion Mi R))
    (hI₀_eq : I₀ = Ideal.span (↑genS : Set (AdicCompletion Mi R)))
    (hlift_span : ∀ t : R, t ∈ (Ideal.span ↑S_F : Ideal R) →
        ∃ δ : AdicCompletion Mi R, δ ∈ I₀ ∧
        evalₐ Mi (n0 + 1) δ = Ideal.Quotient.mk (Mi ^ (n0 + 1)) t)
    (r' : R) (hr' : r' ∈ (Mi ^ K • (FN_n0 : Submodule R R) : Submodule R R)) :
    ∃ (c : AdicCompletion Mi R → AdicCompletion Mi R),
      (∀ g, g ∈ genS → c g ∈ (Ideal.map (algebraMap R (AdicCompletion Mi R)) Mi) ^ K) ∧
      evalₐ Mi (n0 + K + 1) (Finset.sum genS (fun g => c g * g)) =
      Ideal.Quotient.mk (Mi ^ (n0 + K + 1)) r' := by
  refine Submodule.smul_induction_on hr' ?_ ?_
  · intro m hm s hs
    obtain ⟨δ_s, hδ_s_I, hδ_s_eq⟩ := hlift_span s (hS_F ▸ hs)
    have hδ_s_span : δ_s ∈ Ideal.span (↑genS : Set (AdicCompletion Mi R)) :=
      hI₀_eq ▸ hδ_s_I
    obtain ⟨f, _, hf_sum⟩ := Submodule.mem_span_finset.mp hδ_s_span
    refine ⟨fun g => of Mi R m * f g,
      fun g _ => Ideal.mul_mem_right (f g) _
        (by
           rw [← Ideal.map_pow]
           exact Ideal.mem_map_of_mem _ hm), ?_⟩
    have hsum_eq : Finset.sum genS (fun g => (of Mi R m * f g) * g) = of Mi R m * δ_s := by
      have : Finset.sum genS (fun g => of Mi R m * f g * g) =
          of Mi R m * Finset.sum genS (fun g => f g * g) := by
        rw [Finset.mul_sum]
        congr 1
        ext g
        ring_nf
      rw [this, ← hf_sum]
      congr 1
    rw [hsum_eq, map_mul, evalₐ_of]
    have hdiff_ker : evalₐ Mi (n0 + K + 1) δ_s -
        Ideal.Quotient.mk (Mi ^ (n0 + K + 1)) s ∈
        RingHom.ker (Ideal.Quotient.factor
          (Ideal.pow_le_pow_right (show n0 + 1 ≤ n0 + K + 1 by omega))) := by
      rw [RingHom.mem_ker, map_sub,
        show Ideal.Quotient.factor _ (evalₐ Mi (n0 + K + 1) δ_s) =
          evalₐ Mi (n0 + 1) δ_s from factorPow_comp_evalₐ_noeth Mi (by omega) δ_s,
        hδ_s_eq, Ideal.Quotient.factor_mk, sub_self]
    rw [Ideal.Quotient.factor_ker] at hdiff_ker
    have hmk_kills : Ideal.Quotient.mk (Mi ^ (n0 + K + 1)) m *
        (evalₐ Mi (n0 + K + 1) δ_s -
          Ideal.Quotient.mk (Mi ^ (n0 + K + 1)) s) = 0 := by
      obtain ⟨q, hq_mem, hq_eq⟩ := (Ideal.mem_map_iff_of_surjective _
        Ideal.Quotient.mk_surjective).mp hdiff_ker
      rw [← hq_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_le_pow_right (by omega)
        (show m * q ∈ Mi ^ (K + (n0 + 1)) by
           rw [pow_add]
           exact Ideal.mul_mem_mul hm hq_mem)
    rw [mul_sub] at hmk_kills
    rw [sub_eq_zero.mp hmk_kills, show m • s = m * s from rfl, ← map_mul]
  · intro a b ⟨ca, hcaM, hcaeq⟩ ⟨cb, hcbM, hcbeq⟩
    refine ⟨fun g => ca g + cb g,
      fun g hg => ((Ideal.map (algebraMap R (AdicCompletion Mi R)) Mi) ^ K).add_mem
        (hcaM g hg) (hcbM g hg), ?_⟩
    have hexp : Finset.sum genS (fun g => (ca g + cb g) * g) =
        Finset.sum genS (fun g => ca g * g) + Finset.sum genS (fun g => cb g * g) := by
      simp only [add_mul, Finset.sum_add_distrib]
    rw [hexp, map_add, hcaeq, hcbeq, map_add]

end Main
-- Tengoku: root names of this library moved to Tengoku.AndersonConjecture so they do not collide with other libraries (generated)
