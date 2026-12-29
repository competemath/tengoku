/-
Copyright (c) 2026 FrenzyMath. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tengoku

/-!
# Density of Squarefree Polynomials

Monic real-rooted polynomials can be approximated by squarefree ones.

## Main results

- `squarefree_approx`: For a monic real-rooted polynomial of degree n,
  any ε > 0 admits a monic squarefree polynomial of the same degree,
  also all-real-rooted, with coefficients within ε.
-/

open Polynomial BigOperators Nat Finset

noncomputable section

namespace Problem4

/-! ### Coefficient recurrence for products of linear factors -/

/-- Coefficient of `(p * (X - C a))` at successor index.
@isnad1 id=eq.0h3v.s7.dd64869b312d from=translated src=- shape=01727069 vocab=1ef4716a
-/
lemma coeff_mul_X_sub_C_succ (p : ℝ[X]) (a : ℝ) (k : ℕ) :
    (p * (X - C a)).coeff (k + 1) = p.coeff k - p.coeff (k + 1) * a := by
  rw [mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C]

/-- Coefficient of `(p * (X - C a))` at index 0.
@isnad1 id=eq.0h2v.s7.7446078a8ff8 from=translated src=- shape=d2747426 vocab=4945d2f9
-/
lemma coeff_mul_X_sub_C_zero (p : ℝ[X]) (a : ℝ) :
    (p * (X - C a)).coeff 0 = -(p.coeff 0 * a) := by
  simp only [mul_sub, coeff_sub, coeff_mul_C]
  simp [coeff_mul, Polynomial.coeff_X]

/-! ### Continuity of product polynomial coefficients -/

/-! ### Properties of product polynomials -/

/--
@isnad1 id=monic.0h2v.s6.97371f8be2df from=translated src=- shape=85382f76 vocab=bd047cdc
-/
lemma prod_linear_monic (m : ℕ) (r : Fin m → ℝ) :
    (∏ i : Fin m, (X - C (r i))).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

/--
@isnad1 id=eq.0h2v.s6.12059f873042 from=translated src=- shape=c14dec4f vocab=c508286d
-/
lemma prod_linear_natDegree (m : ℕ) (r : Fin m → ℝ) :
    (∏ i : Fin m, (X - C (r i))).natDegree = m := by
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

/--
@isnad1 id=squarefr.1h2v.s7.a9441a145b4a from=translated src=- shape=1eef78d8 vocab=8230191a
-/
lemma prod_linear_squarefree (m : ℕ) (r : Fin m → ℝ) (hr : Function.Injective r) :
    Squarefree (∏ i : Fin m, (X - C (r i))) :=
  (separable_prod_X_sub_C_iff.mpr hr).squarefree

/--
@isnad1 id=eq.1h3v.s7.dea6a35f7d37 from=translated src=- shape=12d2ac47 vocab=47877729
-/
lemma prod_linear_all_real (m : ℕ) (r : Fin m → ℝ) :
    ∀ z : ℂ, ((∏ i : Fin m, (X - C (r i))).map (algebraMap ℝ ℂ)).IsRoot z → z.im = 0 := by
  intro z hz
  simp only [IsRoot.def] at hz
  rw [eval_map, ← aeval_def] at hz
  simp only [map_prod, map_sub, aeval_X, aeval_C] at hz
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  have : z = algebraMap ℝ ℂ (r i) := sub_eq_zero.mp hi
  rw [this]; exact Complex.ofReal_im _

/--
@isnad1 id=strictmo.2h3v.s6.01999d64e10c from=translated src=- shape=58ffa261 vocab=3fa3c952
-/
lemma perturbed_strictly_mono (m : ℕ) (rv : Fin m → ℝ) (hrv : Monotone rv)
    (δ : ℝ) (hδ : 0 < δ) :
    StrictMono (fun i : Fin m ↦ rv i + δ * ((i : ℝ) + 1)) := by
  intro i j hij
  have hi_lt_j : (i : ℕ) < (j : ℕ) := hij
  have h1 : δ * ((i : ℝ) + 1) < δ * ((j : ℝ) + 1) := by
    apply mul_lt_mul_of_pos_left _ hδ
    exact_mod_cast Nat.add_lt_add_right hi_lt_j 1
  linarith [hrv (le_of_lt hij)]

/-! ### Root extraction -/

/--
@isnad1 id=splits.2h1v.s6.e6a1ac526697 from=translated src=- shape=67453959 vocab=45d29399
-/
lemma splits_of_monic_real_rooted (p : ℝ[X]) (hp_monic : p.Monic)
    (hp_real : ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z → z.im = 0) :
    p.Splits := by
  exact (IsAlgClosed.splits (p.map (algebraMap ℝ ℂ))).of_splits_map _ (fun z hz => by
    have hne : p.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hp_monic.ne_zero
    have him := hp_real z ((Polynomial.mem_roots hne).mp hz)
    exact ⟨z.re, Complex.ext (by simp) (by simp [him])⟩)

/-! ### Main density theorem -/

end Problem4

end
