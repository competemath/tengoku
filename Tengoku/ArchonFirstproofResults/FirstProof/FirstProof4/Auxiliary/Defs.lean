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

/-- Coefficient extraction for eTransform.
@isnad1 id=eq.0h3v.s6.ba9424b53c35 from=translated src=- shape=9be84be7 vocab=cb6ab97b
-/
lemma coeff_eTransform (n : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    (eTransform n a).coeff k =
    if k ≤ n then a k / (n.descFactorial k : ℝ) else 0 := by
  simp only [eTransform, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
             Polynomial.coeff_X_pow]
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Ne.symm hbk]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [ite_eq_right hk]
    apply Finset.sum_eq_zero
    intro x hx
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.mem_range] at hx
    exact ite_eq_right (fun heq ↦ by omega)

/-- Coefficient extraction for polyTrunc.
@isnad1 id=eq.0h3v.s6.b17921510503 from=translated src=- shape=549a63df vocab=83918a94
-/
lemma coeff_polyTrunc (d : ℕ) (p : ℝ[X]) (k : ℕ) :
    (polyTrunc d p).coeff k = if k ≤ d then p.coeff k else 0 := by
  simp only [polyTrunc, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
             Polynomial.coeff_X_pow]
  by_cases hk : k ≤ d
  · rw [ite_eq_left hk]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Ne.symm hbk]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [ite_eq_right hk]
    apply Finset.sum_eq_zero
    intro x hx
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.mem_range] at hx
    exact ite_eq_right (fun heq ↦ by omega)

/-- Key property: E_n(p ⊞_n q) = (E_n(p) · E_n(q)) truncated to degree ≤ n.
    This is equation (2.2) from the informal proof.
@isnad1 id=eq.0h3v.s5.c660e9cd458e from=translated src=- shape=bd4a916f vocab=effc8e76
-/
lemma eTransform_boxPlus (n : ℕ) (a b : ℕ → ℝ) :
    eTransform n (boxPlusConv n a b) =
    polyTrunc n (eTransform n a * eTransform n b) := by
  ext k
  rw [coeff_eTransform, coeff_polyTrunc]
  by_cases hk : k ≤ n
  · simp only [hk, ite_true]
    simp only [boxPlusConv, hk, ite_true]
    rw [Polynomial.coeff_mul]
    simp_rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (eTransform n a).coeff i * (eTransform n b).coeff j) k]
    unfold boxPlusCoeff
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [coeff_eTransform, coeff_eTransform]
    simp only [show i ≤ n from by omega, show k - i ≤ n from by omega, ite_true]
    rw [descFactorial_eq_div n k hk, descFactorial_eq_div n i (by omega),
        descFactorial_eq_div n (k - i) (by omega)]
    field_simp
  · simp only [hk, ite_false]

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

/-- Coefficient of p.comp (X - C a) via Taylor expansion.
@isnad1 id=eq.1h4v.s7.e0d21b1b5b57 from=translated src=- shape=6bf9c5e3 vocab=cbfaf5df
-/
lemma coeff_comp_X_sub_C (p : ℝ[X]) (a : ℝ) (j : ℕ) (N : ℕ)
    (hN : p.natDegree < N) :
    (p.comp (Polynomial.X - Polynomial.C a)).coeff j =
    ∑ i ∈ Finset.range N,
      p.coeff i * (-a) ^ (i - j) * (i.choose j) := by
  rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range'
      (Polynomial.C : ℝ →+* ℝ[X]) hN]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [show (Polynomial.X - Polynomial.C a : ℝ[X]) =
    Polynomial.X + Polynomial.C (-a) from by
    rw [Polynomial.C_neg, sub_eq_add_neg]]
  rw [Polynomial.coeff_X_add_C_pow]; ring

/-- The truncated exponential e^{-at} to degree ≤ n.-/
def truncExp (n : ℕ) (a : ℝ) : ℝ[X] :=
  (Finset.range (n + 1)).sum fun k ↦
    Polynomial.C ((-a) ^ k / (k.factorial : ℝ)) * Polynomial.X ^ k

/-- Coefficient extraction for truncExp.
@isnad1 id=eq.0h3v.s6.12f5dfc34943 from=translated src=- shape=97c34a57 vocab=e6b860b1
-/
lemma coeff_truncExp (n : ℕ) (a : ℝ) (k : ℕ) :
    (truncExp n a).coeff k =
    if k ≤ n then (-a) ^ k / (k.factorial : ℝ) else 0 := by
  simp only [truncExp, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk]; rw [Finset.sum_eq_single k]; · simp
    · intro b _ hbk; simp [Ne.symm hbk]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [ite_eq_right hk]; apply Finset.sum_eq_zero; intro x hx
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.mem_range] at hx; exact ite_eq_right (fun heq ↦ by omega)

/-- Binomial theorem for truncated exponentials:
    Σ_{s=0}^k (-a)^s/s! · (-b)^{k-s}/(k-s)! = (-(a+b))^k / k!
@isnad1 id=eq.0h3v.s7.e68db66c79d1 from=translated src=- shape=7dffc48a vocab=4c08e587
-/
lemma exp_product_coeff (a b : ℝ) (k : ℕ) :
    ∑ s ∈ Finset.range (k + 1),
      (-a) ^ s / ↑(s.factorial) *
      ((-b) ^ (k - s) / ↑((k - s).factorial)) =
    (-(a + b)) ^ k / ↑(k.factorial) := by
  have h_fact : (k.factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
  rw [eq_div_iff h_fact, show -(a + b) = -a + -b from by ring,
      add_pow (-a) (-b) k, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro s hs
  rw [Finset.mem_range] at hs
  have hs_fact : (s.factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos s).ne'
  have hks_fact : ((k - s).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos (k - s)).ne'
  have h_choose : ((k.choose s : ℕ) : ℝ) * ↑(s.factorial) *
      ↑((k - s).factorial) = ↑(k.factorial) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
  field_simp
  linarith [show (-a) ^ s * (-b) ^ (k - s) * ↑k.factorial =
    (-a) ^ s * (-b) ^ (k - s) * (↑(k.choose s) *
    ↑s.factorial * ↑(k - s).factorial) from by rw [h_choose]]

/-- Product of truncated exponentials:
    polyTrunc n (truncExp n a * truncExp n b) = truncExp n (a + b).
@isnad1 id=eq.0h3v.s5.a850569f2d65 from=translated src=- shape=5d2c3247 vocab=7a4dfbd9
-/
lemma truncExp_mul (n : ℕ) (a b : ℝ) :
    polyTrunc n (truncExp n a * truncExp n b) =
    truncExp n (a + b) := by
  ext k; rw [coeff_polyTrunc, coeff_truncExp]
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk, ite_eq_left hk, Polynomial.coeff_mul]
    simp_rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun s t ↦ (truncExp n a).coeff s *
        (truncExp n b).coeff t) k]
    have : ∀ s, s ∈ Finset.range (k + 1) →
        (truncExp n a).coeff s *
        (truncExp n b).coeff (k - s) =
        (-a) ^ s / ↑s.factorial *
        ((-b) ^ (k - s) / ↑(k - s).factorial) := by
      intro s hs; rw [Finset.mem_range] at hs
      rw [coeff_truncExp, coeff_truncExp,
          ite_eq_left (by omega : s ≤ n),
          ite_eq_left (by omega : k - s ≤ n)]
    rw [Finset.sum_congr rfl this]
    exact exp_product_coeff a b k
  · rw [ite_eq_right hk, ite_eq_right hk]

-- Taylor expansion + factorial algebra for coefficient reindexing
/-- Key coefficient identity for E-transform translation:
    the Taylor expansion coefficients divided by descFactorial
    equal the Cauchy product of truncated exponential and
    E-transform coefficients.
@isnad1 id=eq.2h4v.s8.5112b1dd71d9 from=translated src=- shape=11239347 vocab=36547302
-/
lemma eTransform_translate_coeff (n m : ℕ) (p : ℝ[X]) (a : ℝ)
    (_hp : p.natDegree ≤ n) (hm : m ≤ n) :
    (∑ i ∈ Finset.range (n + 1),
      p.coeff i * (-a) ^ (i - (n - m)) *
      ↑(i.choose (n - m))) /
      (n.descFactorial m : ℝ) =
    ∑ s ∈ Finset.range (m + 1),
      ((-a) ^ s / ↑(s.factorial)) *
      (p.coeff (n - (m - s)) /
       ↑(n.descFactorial (m - s))) := by
  rw [Finset.sum_div]
  rw [show n + 1 = (n - m) + (m + 1) from by omega,
      Finset.sum_range_add]
  have h_zero : ∑ x ∈ Finset.range (n - m),
      p.coeff x * (-a) ^ (x - (n - m)) *
      ↑(x.choose (n - m)) /
      (n.descFactorial m : ℝ) = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [h_zero, zero_add]
  apply Finset.sum_congr rfl; intro s hs
  rw [Finset.mem_range] at hs
  rw [show n - m + s - (n - m) = s from by omega]
  rw [Nat.choose_symm_of_eq_add
    (show n - m + s = (n - m) + s from by omega)]
  rw [show n - m + s = n - (m - s) from by omega]
  have key := choose_div_descFactorial n m s hm (by omega)
  rw [show n - m + s = n - (m - s) from by omega] at key
  have hdf_m := descFactorial_ne_zero_real n m hm
  have hdf_ms := descFactorial_ne_zero_real n (m - s) (by omega)
  have hs_fact := factorial_ne_zero_real s
  have key_mul : (↑((n - (m - s)).choose s) : ℝ) *
      ↑s.factorial * ↑(n.descFactorial (m - s)) =
      ↑(n.descFactorial m) := by
    have := (div_eq_div_iff hdf_m
      (mul_ne_zero hs_fact hdf_ms)).mp key
    linarith
  field_simp
  have : p.coeff (n - (m - s)) * (-a) ^ s *
      ↑((n - (m - s)).choose s) * ↑s.factorial *
      ↑(n.descFactorial (m - s)) =
      p.coeff (n - (m - s)) * (-a) ^ s *
      (↑((n - (m - s)).choose s) * ↑s.factorial *
       ↑(n.descFactorial (m - s))) := by ring
  rw [this, key_mul]

-- Cauchy product + coefficient comparison for translation identity
/-- E-transform of translated polynomial:
    E_n(polyToCoeffs(p(x-a), n)) = polyTrunc n (truncExp a * E_n(p)).
    This is the formal version of E_n(p_a) = (e^{-at} E_n(p))_{≤n}.
@isnad1 id=eq.1h3v.s7.d33f102d8a7d from=translated src=- shape=4027d5a9 vocab=a75add00
-/
lemma eTransform_translate (n : ℕ) (p : ℝ[X]) (a : ℝ)
    (hp : p.natDegree ≤ n) :
    eTransform n (polyToCoeffs (p.comp
      (Polynomial.X - Polynomial.C a)) n) =
    polyTrunc n (truncExp n a *
      eTransform n (polyToCoeffs p n)) := by
  ext m; rw [coeff_eTransform, coeff_polyTrunc]
  by_cases hm : m ≤ n
  · rw [ite_eq_left hm, ite_eq_left hm]
    simp only [polyToCoeffs]
    rw [coeff_comp_X_sub_C p a (n - m) (n + 1) (by omega)]
    rw [eTransform_translate_coeff n m p a hp hm]
    rw [Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun s t ↦ (truncExp n a).coeff s *
            (eTransform n (polyToCoeffs p n)).coeff t) m]
    apply Finset.sum_congr rfl; intro s hs
    rw [Finset.mem_range] at hs
    rw [coeff_truncExp, ite_eq_left (by omega : s ≤ n)]
    rw [coeff_eTransform, ite_eq_left (by omega : m - s ≤ n)]
    simp [polyToCoeffs]
  · rw [ite_eq_right hm, ite_eq_right hm]

/-- Coefficient extraction for coeffsToPoly.
@isnad1 id=eq.0h3v.s6.fc2a16f0ca6d from=translated src=- shape=989d6aba vocab=ca526342
-/
lemma coeff_coeffsToPoly (a : ℕ → ℝ) (n j : ℕ) :
    (coeffsToPoly a n).coeff j = if j ≤ n then a (n - j) else 0 := by
  simp only [coeffsToPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
             Polynomial.coeff_X_pow]
  by_cases hj : j ≤ n
  · rw [ite_eq_left hj]; rw [Finset.sum_eq_single (n - j)]
    · simp [show n - (n - j) = j from by omega]
    · intro b hb hbk; simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.mem_range] at hb; exact ite_eq_right (by omega)
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [ite_eq_right hj]; apply Finset.sum_eq_zero; intro x hx
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.mem_range] at hx; exact ite_eq_right (by omega)

/-- Round-trip: polyToCoeffs ∘ coeffsToPoly = id for k ≤ n.
@isnad1 id=eq.1h3v.s4.1700ef883c86 from=translated src=- shape=e279691a vocab=09dac58a
-/
lemma polyToCoeffs_coeffsToPoly (a : ℕ → ℝ) (n k : ℕ)
    (hk : k ≤ n) :
    polyToCoeffs (coeffsToPoly a n) n k = a k := by
  simp only [polyToCoeffs, coeff_coeffsToPoly]
  rw [ite_eq_left (by omega : n - k ≤ n)]
  congr 1; omega

/-- Round-trip: coeffsToPoly ∘ polyToCoeffs = id for degree ≤ n.
@isnad1 id=eq.1h2v.s4.1e5f58a43837 from=translated src=- shape=075477b9 vocab=5fbd7ec7
-/
lemma coeffsToPoly_polyToCoeffs (p : ℝ[X]) (n : ℕ)
    (hp : p.natDegree ≤ n) :
    coeffsToPoly (polyToCoeffs p n) n = p := by
  ext j; rw [coeff_coeffsToPoly]
  by_cases hj : j ≤ n
  · rw [ite_eq_left hj]; simp [polyToCoeffs]; congr 1; omega
  · rw [ite_eq_right hj]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt
      (by omega)).symm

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

/-- coeffsToPoly depends only on values at indices ≤ n.
@isnad1 id=eq.1h3v.s5.eb0a056efefb from=translated src=- shape=7535e07b vocab=9d3c2325
-/
lemma coeffsToPoly_congr (f g : ℕ → ℝ) (n : ℕ)
    (h : ∀ k, k ≤ n → f k = g k) :
    coeffsToPoly f n = coeffsToPoly g n := by
  simp only [coeffsToPoly]
  apply Finset.sum_congr rfl; intro k hk
  rw [Finset.mem_range] at hk
  rw [h k (by omega)]

/-- polyBoxPlus produces a polynomial of degree ≤ n.
@isnad1 id=le.0h3v.s4.5fe6a5cd17a9 from=translated src=- shape=e5162b1e vocab=12ebc5e7
-/
lemma natDegree_polyBoxPlus_le (n : ℕ) (p q : ℝ[X]) :
    (polyBoxPlus n p q).natDegree ≤ n := by
  unfold polyBoxPlus; exact natDegree_coeffsToPoly_le _ _

/-- The top coefficient of `polyBoxPlus n p q` is 1 when both inputs are monic of degree n.
@isnad1 id=eq.4h3v.s6.a2b5b3e7a978 from=translated src=- shape=512f5f78 vocab=0b2d4c87
-/
lemma polyBoxPlus_coeff_top (n : ℕ) (p q : ℝ[X])
    (hp_monic : p.Monic) (hq_monic : q.Monic)
    (hp_deg : p.natDegree = n) (hq_deg : q.natDegree = n) :
    (polyBoxPlus n p q).coeff n = 1 := by
  simp only [polyBoxPlus, coeff_coeffsToPoly, ite_eq_left (le_refl n), Nat.sub_self]
  unfold boxPlusConv boxPlusCoeff
  simp only [show (0 : ℕ) ≤ n from Nat.zero_le n, ite_true, Nat.sub_zero]
  rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero]
  have ha0 : polyToCoeffs p n 0 = 1 := by
    simp only [polyToCoeffs, Nat.sub_zero]
    rw [show n = p.natDegree from hp_deg.symm]; exact hp_monic.leadingCoeff
  have hb0 : polyToCoeffs q n 0 = 1 := by
    simp only [polyToCoeffs, Nat.sub_zero]
    rw [show n = q.natDegree from hq_deg.symm]; exact hq_monic.leadingCoeff
  rw [ha0, hb0]; have hn_fac : (n.factorial : ℝ) ≠ 0 := factorial_ne_zero_real n
  field_simp

/-- `polyBoxPlus n p q` has natDegree exactly n when both inputs are monic of degree n.
@isnad1 id=eq.4h3v.s5.1d2f9a94ac34 from=translated src=- shape=c2bdec21 vocab=ffe83efb
-/
lemma polyBoxPlus_natDegree (n : ℕ) (p q : ℝ[X])
    (hp_monic : p.Monic) (hq_monic : q.Monic)
    (hp_deg : p.natDegree = n) (hq_deg : q.natDegree = n) :
    (polyBoxPlus n p q).natDegree = n :=
  le_antisymm (natDegree_polyBoxPlus_le n p q)
    (Polynomial.le_natDegree_of_ne_zero (by
      rw [polyBoxPlus_coeff_top n p q hp_monic hq_monic hp_deg hq_deg]; exact one_ne_zero))

/-- `polyBoxPlus n p q` is monic when both inputs are monic of degree n.
@isnad1 id=monic.4h3v.s5.9cca3f926418 from=translated src=- shape=dfa7a9a7 vocab=ffe83efb
-/
lemma polyBoxPlus_monic (n : ℕ) (p q : ℝ[X])
    (hp_monic : p.Monic) (hq_monic : q.Monic)
    (hp_deg : p.natDegree = n) (hq_deg : q.natDegree = n) :
    (polyBoxPlus n p q).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff,
    polyBoxPlus_natDegree n p q hp_monic hq_monic hp_deg hq_deg]
  exact polyBoxPlus_coeff_top n p q hp_monic hq_monic hp_deg hq_deg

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

/-- Uniform Lipschitz bound for polyBoxPlus: the constant C depends only on n and q,
    not on the polynomials being compared or the perturbation size δ.
@isnad1 id=ex.0h2v.s7.6a65e14f2eba from=translated src=- shape=a822d8c0 vocab=36413d8a
-/
lemma coeff_polyBoxPlus_uniform (n : ℕ) (q : ℝ[X]) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p₁ p₂ : ℝ[X]) (δ : ℝ), 0 < δ →
      (∀ k, |p₁.coeff k - p₂.coeff k| ≤ δ) →
      ∀ k, |(polyBoxPlus n p₁ q).coeff k - (polyBoxPlus n p₂ q).coeff k| ≤ C * δ := by
  let B : ℕ → ℝ := fun m ↦ (Finset.range (m + 1)).sum fun i ↦
    |((↑(n - i).factorial * ↑(n - (m - i)).factorial : ℝ) /
      (↑n.factorial * ↑(n - m).factorial))| * |q.coeff (n - (m - i))|
  have hBnn : ∀ m, 0 ≤ B m := fun m ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨1 + (Finset.range (n + 1)).sum B,
    by linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.range (n + 1)) ↦ hBnn m], ?_⟩
  intro p₁ p₂ δ hδ hp j
  by_cases hj : j ≤ n
  · have hdiff :
        (polyBoxPlus n p₁ q).coeff j - (polyBoxPlus n p₂ q).coeff j =
        (Finset.range (n - j + 1)).sum (fun i ↦
          ↑(n - i).factorial * ↑(n - ((n - j) - i)).factorial /
            (↑n.factorial * ↑(n - (n - j)).factorial) *
          (p₁.coeff (n - i) - p₂.coeff (n - i)) * q.coeff (n - ((n - j) - i))) := by
      simp only [polyBoxPlus, coeff_coeffsToPoly, ite_eq_left hj, boxPlusConv,
        ite_eq_left (show n - j ≤ n by omega), boxPlusCoeff, polyToCoeffs]
      rw [← Finset.sum_sub_distrib]; congr 1; ext i; ring
    rw [hdiff]
    have h_tri := Finset.abs_sum_le_sum_abs
      (fun i ↦ ↑(n - i).factorial * ↑(n - ((n - j) - i)).factorial /
          (↑n.factorial * ↑(n - (n - j)).factorial) *
        (p₁.coeff (n - i) - p₂.coeff (n - i)) * q.coeff (n - ((n - j) - i)))
      (Finset.range (n - j + 1))
    have h_bound : (Finset.range (n - j + 1)).sum (fun i ↦
        |↑(n - i).factorial * ↑(n - ((n - j) - i)).factorial /
            (↑n.factorial * ↑(n - (n - j)).factorial) *
          (p₁.coeff (n - i) - p₂.coeff (n - i)) * q.coeff (n - ((n - j) - i))|) ≤
        B (n - j) * δ := by
      have hle : ∀ i ∈ Finset.range (n - j + 1),
          |((↑(n - i).factorial * ↑(n - ((n - j) - i)).factorial : ℝ) /
              (↑n.factorial * ↑(n - (n - j)).factorial)) *
            (p₁.coeff (n - i) - p₂.coeff (n - i)) * q.coeff (n - ((n - j) - i))| ≤
          |((↑(n - i).factorial * ↑(n - ((n - j) - i)).factorial : ℝ) /
              (↑n.factorial * ↑(n - (n - j)).factorial))| *
            |q.coeff (n - ((n - j) - i))| * δ := by
        intro i _
        rw [abs_mul, abs_mul]
        calc _ = |((↑(n - i).factorial * ↑(n - ((n - j) - i)).factorial : ℝ) /
                   (↑n.factorial * ↑(n - (n - j)).factorial))| *
                 |q.coeff (n - ((n - j) - i))| *
                 |p₁.coeff (n - i) - p₂.coeff (n - i)| := by ring
          _ ≤ _ := by
              apply mul_le_mul_of_nonneg_left (hp (n - i))
              exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have h := Finset.sum_le_sum hle
      rw [← Finset.sum_mul] at h; exact h
    have h_slot : B (n - j) * δ ≤ (Finset.range (n + 1)).sum B * δ :=
      mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun m _ ↦ hBnn m) (Finset.mem_range.mpr (by omega)))
        (le_of_lt hδ)
    nlinarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.range (n + 1)) ↦ hBnn m]
  · simp only [polyBoxPlus, coeff_coeffsToPoly, ite_eq_right hj, sub_self, abs_zero]
    nlinarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.range (n + 1)) ↦ hBnn m]

end Problem4

end
-- Tengoku: 1 notation(s) of this module made scoped so they do not change other libraries (generated)
