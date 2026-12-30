import Tengoku.Seed.Analysis.Fourier.AddCircle
import Tengoku.Seed.Analysis.SpecialFunctions.Complex.CircleMap

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Explicit Fourier characters on the circle of period two pi

Character multiplication in the argument, reflection, natural frequencies as powers of the
first character, the unit-circle parametrisation, uniform-grid roots of unity, and the
real-angle cosine and sine formulas are generic Fourier facts used by the sharp Jackson
square-wave duality and the analytic Chebyshev (Fourier) reconstruction.
The scoped instance `NLAlib.TwoPi.fact_zero_lt_two_pi` (`open scoped NLAlib.TwoPi`) supplies
the period fact `0 < 2π` to every file working on `AddCircle (2 * π)`.

Upstreaming note: `fourier_apply_add` (`fourier_apply` with `AddCircle.toCircle_add`),
`fourier_apply_neg` (`fourier_apply` with `smul_neg`) and `fourier_nat_eq_pow` (induction on
Mathlib's `fourier_add`) are short corollaries of Mathlib's `Mathlib/Analysis/Fourier/AddCircle`
API, stated for period `2π` only; candidates for upstreaming for a general period `T`.
-/

noncomputable section
namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib 
open Complex
open scoped Real

namespace Tengoku.Nlalib.NLAlib

namespace TwoPi

/-- `0 < 2π` as a `Fact`, the period hypothesis Mathlib's `AddCircle (2 * π)` API (Haar
measure, Fourier characters) needs. Scoped rather than global, as in Mathlib's own local
instance (`Mathlib/Analysis/Polynomial/Fourier.lean`); activate it with
`open scoped NLAlib.TwoPi`.
@isnad1 id=fact.0h0v.s4.f61dd76c7f3a from=translated src=- shape=d0e17bf9 vocab=fe6d89ed
-/
scoped instance fact_zero_lt_two_pi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

end TwoPi

open scoped TwoPi

/-- Fourier characters multiply under addition of their circle arguments.
Source: Mathlib's additive-circle Fourier definition; used by sharp `jackson-lipschitz`.
@isnad1 id=eq.0h3v.s9.4bdeed57622c from=translated src=- shape=c0ef6e7b vocab=547441e9
-/
theorem fourier_apply_add (k : ℤ) (x y : AddCircle (2 * Real.pi)) :
    AddCircle.fourier k (x + y) = AddCircle.fourier k x * AddCircle.fourier k y := by
  simp only [AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- A uniform `N`-grid step has the standard complex root-of-unity Fourier value.
Source: Mathlib's additive-circle Fourier definition; used by sharp `jackson-lipschitz`.
@isnad1 id=eq.1h2v.s8.bf4c5d7a474d from=translated src=- shape=1e5e4d90 vocab=0679eb0f
-/
theorem fourier_nat_div_period (k N : ℕ) (hN : 0 < N) :
    AddCircle.fourier (k : ℤ) ((2 * Real.pi / N : ℝ) : AddCircle (2 * Real.pi)) =
      Complex.exp (2 * Real.pi * I * (k : ℂ) / (N : ℂ)) := by
  rw [AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  field_simp [Nat.cast_ne_zero.mpr hN.ne']

/-- The `N`-th character is one at a uniform `N`-grid step.
Source: roots of unity; used by sharp `jackson-lipschitz`.
@isnad1 id=eq.1h1v.s8.84aa2838fab9 from=translated src=- shape=1ee6e46e vocab=a1171741
-/
theorem fourier_nat_div_period_eq_one (N : ℕ) (hN : 0 < N) :
    AddCircle.fourier (N : ℤ) ((2 * Real.pi / N : ℝ) : AddCircle (2 * Real.pi)) = 1 := by
  rw [fourier_nat_div_period N N hN]
  exact (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hN.ne').mpr (dvd_refl N)

/-- A character with positive frequency below `N` is not one at a uniform `N`-grid step.
Source: roots of unity; used by sharp `jackson-lipschitz`.
@isnad1 id=ne.2h2v.s8.a4319c2307b1 from=translated src=- shape=2250e6b9 vocab=a1171741
-/
theorem fourier_nat_div_period_ne_one {k N : ℕ} (hk : 0 < k) (hkN : k < N) :
    AddCircle.fourier (k : ℤ) ((2 * Real.pi / N : ℝ) : AddCircle (2 * Real.pi)) ≠ 1 := by
  intro hone
  rw [fourier_nat_div_period k N (hk.trans hkN)] at hone
  have hdvd := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (Nat.ne_of_gt (hk.trans hkN))).mp hone
  exact (Nat.le_of_dvd hk hdvd).not_gt hkN

/-- The real part of a period-`2π` Fourier monomial is the usual cosine frequency.
Source: Trefethen, ATAP, Chapters 3 and 8; used by analytic Chebyshev approximation
and sharp Jackson. Relocated unchanged from `NLAlib.Polynomial.FunctionApproximation.AnalyticApproximation`.
@isnad1 id=eq.0h2v.s7.135df07e1e51 from=translated src=- shape=2dc20dc6 vocab=fd2a69f2
-/
theorem re_fourier_nat_coe_eq_cos (k : ℕ) (θ : ℝ) :
    (AddCircle.fourier (k : ℤ) (θ : AddCircle (2 * Real.pi))).re = Real.cos ((k : ℝ) * θ) := by
  rw [AddCircle.fourier_coe_apply]
  push_cast
  have heq : 2 * (Real.pi : ℂ) * I * (k : ℂ) * (θ : ℂ) / (2 * Real.pi) =
      (((k : ℝ) * θ : ℝ) : ℂ) * I := by
    push_cast
    field_simp
  rw [heq]
  rw [Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]

/-- The imaginary part of the natural Fourier character at a real angle is its sine.
Source: Mathlib's additive-circle Fourier definition; used by sharp `jackson-lipschitz`.
@isnad1 id=eq.0h2v.s7.506d349af3ab from=translated src=- shape=2dc20dc6 vocab=19f0436f
-/
theorem im_fourier_nat_coe_eq_sin (k : ℕ) (t : ℝ) :
    (AddCircle.fourier (k : ℤ) (t : AddCircle (2 * Real.pi))).im = Real.sin ((k : ℝ) * t) := by
  rw [AddCircle.fourier_coe_apply]
  push_cast
  have heq : 2 * (Real.pi : ℂ) * I * (k : ℂ) * (t : ℂ) / (2 * Real.pi) =
      (((k : ℝ) * t : ℝ) : ℂ) * I := by
    push_cast
    field_simp
  rw [heq, Complex.exp_mul_I]
  simp only [Complex.add_im, Complex.mul_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]

/-- Reflecting a Fourier monomial in the circle reverses its frequency.
Source: Mathlib additive-circle Fourier definition; helper for `chebyshev-approx-analytic`.
@isnad1 id=eq.0h2v.s9.0fba3128eb28 from=translated src=- shape=fc2f7a2c vocab=1f273f27
-/
theorem fourier_apply_neg (k : ℤ) (θ : AddCircle (2 * Real.pi)) :
    AddCircle.fourier k (-θ) = AddCircle.fourier (-k) θ := by
  simp only [AddCircle.fourier_apply, smul_neg, neg_smul]

/-- Natural Fourier frequencies are powers of the first unit-circle monomial.
Source: Mathlib additive-circle Fourier multiplication; helper for `chebyshev-approx-analytic`.
@isnad1 id=eq.0h2v.s8.78dc5b41f7c8 from=translated src=- shape=85a73c83 vocab=0ac32d2c
-/
theorem fourier_nat_eq_pow (k : ℕ) (θ : AddCircle (2 * Real.pi)) :
    AddCircle.fourier (k : ℤ) θ = AddCircle.fourier 1 θ ^ k := by
  induction k with
  | zero => simp only [Nat.cast_zero, AddCircle.fourier_zero, pow_zero]
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, AddCircle.fourier_add, ih, pow_succ]

/-- Fourier monomials of period `2π` equal the unit-circle parametrization at frequency one.
Source: Mathlib additive-circle Fourier definition; helper for `chebyshev-approx-analytic`.
@isnad1 id=eq.0h1v.s7.e2e9342869f6 from=translated src=- shape=1c3dd93f vocab=d416ebf3
-/
theorem fourier_one_eq_circleMap (θ : ℝ) :
    AddCircle.fourier 1 (θ : AddCircle (2 * Real.pi)) = circleMap 0 1 θ := by
  rw [AddCircle.fourier_coe_apply]
  simp only [circleMap, Complex.ofReal_one, one_mul, zero_add]
  congr 1
  push_cast
  field_simp

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
