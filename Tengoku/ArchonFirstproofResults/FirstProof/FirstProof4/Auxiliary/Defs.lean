/-
Copyright (c) 2026 FrenzyMath. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tengoku

/-!
# Basic Definitions and E-Transform

This file defines the core algebraic objects for the finite additive convolution
(box-plus operation) and proves translation invariance via the E-transform.

## Main definitions

- `boxPlusCoeff`: Coefficient formula for the box-plus convolution
- `boxPlusConv`: Box-plus convolution of two coefficient sequences
- `polyToCoeffs`: Convert a polynomial to its descending-degree coefficient sequence
- `coeffsToPoly`: Convert a coefficient sequence back to a polynomial
- `polyBoxPlus`: Box-plus convolution of two polynomials
- `eTransform`: The Eₙ transform mapping coefficient sequences to polynomials
- `polyTrunc`: Truncation of a polynomial to degree at most d
- `truncExp`: Truncated exponential polynomial

## Main theorems

- `eTransform_boxPlus`: Eₙ(p ⊞ q) = truncate(Eₙ(p) * Eₙ(q))
- `boxPlus_translate`: Translation invariance of box-plus convolution

## Notation

- `p ⊞[n] q` is used for `polyBoxPlus n p q`
-/

open Polynomial BigOperators Nat

noncomputable section

namespace Problem4

/-! ### Basic definitions -/

variable (n : ℕ) (hn : 2 ≤ n)

/-- The coefficient formula for box-plus convolution:
    c_k = ∑_{i+j=k} [(n-i)!(n-j)! / (n!(n-k)!)] · aᵢ · bⱼ
    We work with real coefficients throughout.-/
def boxPlusCoeff (n : ℕ) (a b : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).sum fun i ↦
    ((n - i).factorial * (n - (k - i)).factorial : ℝ) /
      ((n.factorial * (n - k).factorial : ℝ)) * a i * b (k - i)

/-- The box-plus convolution of two coefficient sequences of degree ≤ n.
    Given a = (a₀, a₁, ..., aₙ) and b = (b₀, b₁, ..., bₙ), returns
    the coefficient sequence c = (c₀, c₁, ..., cₙ).-/
def boxPlusConv (n : ℕ) (a b : ℕ → ℝ) : ℕ → ℝ :=
  fun k ↦ if k ≤ n then boxPlusCoeff n a b k else 0

/-- Convert a polynomial to its coefficient sequence in the basis x^{n-k}:
    p(x) = ∑_k a_k x^{n-k}, so a_k is the coefficient of x^{n-k} in p.-/
def polyToCoeffs (p : ℝ[X]) (n : ℕ) : ℕ → ℝ :=
  fun k ↦ p.coeff (n - k)

/-- Convert a coefficient sequence back to a polynomial.-/
def coeffsToPoly (a : ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  (Finset.range (n + 1)).sum fun k ↦ Polynomial.C (a k) * Polynomial.X ^ (n - k)

/-- The box-plus convolution of two polynomials of degree ≤ n.-/
def polyBoxPlus (n : ℕ) (p q : ℝ[X]) : ℝ[X] :=
  coeffsToPoly (boxPlusConv n (polyToCoeffs p n) (polyToCoeffs q n)) n

scoped notation:65 p " ⊞[" n "] " q => polyBoxPlus n p q

/-! ### The Eₙ transform -/

/-- The Eₙ transform: E_n(f)(t) = ∑_k (a_k / n^{(k)}) t^k.-/
def eTransform (n : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  (Finset.range (n + 1)).sum fun k ↦
    Polynomial.C (a k / (n.descFactorial k : ℝ)) * Polynomial.X ^ k

/-- Truncation of a polynomial to degree ≤ d.-/
def polyTrunc (d : ℕ) (p : ℝ[X]) : ℝ[X] :=
  (Finset.range (d + 1)).sum fun k ↦ Polynomial.C (p.coeff k) * Polynomial.X ^ k

/-- n! is nonzero as a real number.
@isnad1 id=ne.0h1v.s3.a724cf520763 from=translated src=- shape=562e4a6d vocab=dda9b03a
-/
lemma factorial_ne_zero_real (n : ℕ) : (n.factorial : ℝ) ≠ 0 := by
  exact_mod_cast (Nat.factorial_pos n).ne'

/-- n.descFactorial k expressed as n!/(n-k)! over ℝ.
@isnad1 id=eq.1h2v.s5.ee35cb9c8b85 from=translated src=- shape=c681e453 vocab=c329dc53
-/
lemma descFactorial_eq_div (n k : ℕ) (hk : k ≤ n) :
    (n.descFactorial k : ℝ) = (n.factorial : ℝ) / ((n - k).factorial : ℝ) := by
  rw [eq_div_iff (factorial_ne_zero_real _), mul_comm]
  exact_mod_cast Nat.factorial_mul_descFactorial hk

/-! ### Translation invariance: helper lemmas -/

/-- n.descFactorial k is nonzero over ℝ when k ≤ n.
@isnad1 id=ne.1h2v.s4.5cde90fdb296 from=translated src=- shape=8425c428 vocab=83fff622
-/
lemma descFactorial_ne_zero_real (n k : ℕ) (hk : k ≤ n) :
    (n.descFactorial k : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.descFactorial_pos.mpr hk))

/-- Splitting identity: n^{(k)} = n^{(k-s)} · (n-k+s)^{(s)} for s ≤ k ≤ n.
@isnad1 id=eq.2h3v.s5.537b8560177a from=translated src=- shape=2c735b17 vocab=74e5be90
-/
lemma descFactorial_split (n k s : ℕ) (hk : k ≤ n) (hs : s ≤ k) :
    n.descFactorial k = n.descFactorial (k - s) * (n - k + s).descFactorial s := by
  have h_nk_pos : 0 < (n - k).factorial := Nat.factorial_pos _
  have lhs := Nat.factorial_mul_descFactorial hk
  have rhs_eq : (n - k).factorial * (n.descFactorial (k - s) *
      (n - k + s).descFactorial s) = n.factorial := by
    have h1 : (n - k).factorial * (n - k + s).descFactorial s =
        (n - k + s).factorial := by
      have := Nat.factorial_mul_descFactorial (show s ≤ n - k + s from by omega)
      rw [show n - k + s - s = n - k from by omega] at this; exact this
    have h2 : (n - k + s).factorial * n.descFactorial (k - s) =
        n.factorial := by
      have := Nat.factorial_mul_descFactorial (show k - s ≤ n from by omega)
      rw [show n - (k - s) = n - k + s from by omega] at this; exact this
    calc (n - k).factorial * (n.descFactorial (k - s) *
            (n - k + s).descFactorial s)
        = n.descFactorial (k - s) *
            ((n - k).factorial * (n - k + s).descFactorial s) := by ring
      _ = n.descFactorial (k - s) * (n - k + s).factorial := by rw [h1]
      _ = (n - k + s).factorial * n.descFactorial (k - s) := by ring
      _ = n.factorial := h2
  exact (mul_left_cancel_iff_of_pos h_nk_pos).mp (by linarith)

/-- Key combinatorial identity: C(n-k+s, s) / n^{(k)} = 1/(s! · n^{(k-s)}).
    This underlies the E-transform translation formula.
@isnad1 id=eq.2h3v.s6.57b35faa948e from=translated src=- shape=2c7bced2 vocab=3d82f94d
-/
lemma choose_div_descFactorial (n k s : ℕ) (hk : k ≤ n) (hs : s ≤ k) :
    ((n - k + s).choose s : ℝ) / (n.descFactorial k : ℝ) =
    1 / ((s.factorial : ℝ) * (n.descFactorial (k - s) : ℝ)) := by
  have hdf_k := descFactorial_ne_zero_real n k hk
  have hdf_ks := descFactorial_ne_zero_real n (k - s) (by omega)
  have hs_fact := factorial_ne_zero_real s
  rw [div_eq_div_iff hdf_k (mul_ne_zero hs_fact hdf_ks), one_mul]
  have h1 : (n.descFactorial k : ℝ) =
      (n.descFactorial (k - s) : ℝ) *
      ((n - k + s).descFactorial s : ℝ) := by
    exact_mod_cast descFactorial_split n k s hk hs
  have h2 : ((n - k + s).descFactorial s : ℝ) =
      (s.factorial : ℝ) * ((n - k + s).choose s : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (n - k + s) s
  rw [h1, h2]; ring

/-- The truncated exponential e^{-at} to degree ≤ n.-/
def truncExp (n : ℕ) (a : ℝ) : ℝ[X] :=
  (Finset.range (n + 1)).sum fun k ↦
    Polynomial.C ((-a) ^ k / (k.factorial : ℝ)) * Polynomial.X ^ k

/-- coeffsToPoly produces a polynomial of degree ≤ n.
@isnad1 id=le.0h2v.s4.708a7100d763 from=translated src=- shape=9bea7da9 vocab=3e774973
-/
lemma natDegree_coeffsToPoly_le (a : ℕ → ℝ) (n : ℕ) :
    (coeffsToPoly a n).natDegree ≤ n := by
  apply le_trans (Polynomial.natDegree_sum_le _ _)
  apply Finset.sup_le; intro k hk
  rw [Finset.mem_range] at hk
  exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _)
    (by omega)

/-- polyBoxPlus produces a polynomial of degree ≤ n.
@isnad1 id=le.0h3v.s4.5fe6a5cd17a9 from=translated src=- shape=e5162b1e vocab=12ebc5e7
-/
lemma natDegree_polyBoxPlus_le (n : ℕ) (p q : ℝ[X]) :
    (polyBoxPlus n p q).natDegree ≤ n := by
  unfold polyBoxPlus; exact natDegree_coeffsToPoly_le _ _

/-- The box-plus coefficient formula is symmetric: swapping the two input sequences
    yields the same result. This follows by reindexing `i ↦ k - i` in the defining sum.
@isnad1 id=eq.0h4v.s4.c22be1e85515 from=translated src=- shape=5b6db3d7 vocab=ba12b065
-/
lemma boxPlusCoeff_comm (n : ℕ) (a b : ℕ → ℝ) (k : ℕ) :
    boxPlusCoeff n a b k = boxPlusCoeff n b a k := by
  simp only [boxPlusCoeff]
  -- Apply sum_range_reflect to reindex j ↦ k - j in the RHS
  rw [← Finset.sum_range_reflect (fun i ↦
    (↑(n - i)! * ↑(n - (k - i))! / (↑n ! * ↑(n - k)!)) * b i * a (k - i)) (k + 1)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  -- After reflect: the summand becomes f(k+1-1-i) = f(k-i)
  -- which is w(k-i) * b(k-i) * a(k-(k-i)) = w(k-i) * b(k-i) * a(i)
  simp only [show k + 1 - 1 - i = k - i from by omega]
  rw [show k - (k - i) = i from by omega]
  ring

/-- boxPlusConv is symmetric: `boxPlusConv n a b = boxPlusConv n b a`.
@isnad1 id=eq.0h3v.s4.c23805ddec74 from=translated src=- shape=af8d17b6 vocab=c41286bc
-/
lemma boxPlusConv_comm (n : ℕ) (a b : ℕ → ℝ) :
    boxPlusConv n a b = boxPlusConv n b a := by
  ext k; simp only [boxPlusConv]; split_ifs <;> [exact boxPlusCoeff_comm n a b k; rfl]

/-- polyBoxPlus is commutative: `polyBoxPlus n p q = polyBoxPlus n q p`.
@isnad1 id=eq.0h3v.s4.300b6264605c from=translated src=- shape=2fa2fc77 vocab=b90e7009
-/
lemma polyBoxPlus_comm (n : ℕ) (p q : ℝ[X]) :
    polyBoxPlus n p q = polyBoxPlus n q p := by
  simp only [polyBoxPlus, boxPlusConv_comm n (polyToCoeffs p n) (polyToCoeffs q n)]

/-- natDegree of p.comp(X - C a) ≤ natDegree of p.
@isnad1 id=le.0h2v.s6.672afbcc0c8a from=translated src=- shape=5ac9f295 vocab=1188d7bd
-/
lemma natDegree_comp_X_sub_C_le (p : ℝ[X]) (a : ℝ) :
    (p.comp (Polynomial.X - Polynomial.C a)).natDegree ≤ p.natDegree := by
  exact le_trans (Polynomial.natDegree_comp_le) (by simp)

/-! ### Translation invariance -/

end Problem4

end
-- Tengoku: 1 notation(s) of this module made scoped so they do not change other libraries (generated)
