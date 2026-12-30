import Tengoku.Nlalib.NLAlib.Polynomial.FunctionApproximation.AnalyticCoefficients
import Tengoku.Seed.Analysis.Fourier.AddCircle
import Tengoku.Nlalib.NLAlib.ForMathlib.Analysis.FourierCircle
import Tengoku.Seed.Analysis.SpecificLimits.Normed
import Tengoku.Seed.MeasureTheory.Measure.Haar.Unique
import Tengoku.Nlalib.NLAlib.Polynomial.Chebyshev.Core

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/
/-!
# Fourier reconstruction of analytic Chebyshev series

This module identifies the Joukowski contour coefficients with the Fourier coefficients of
the continuous circle pullback. It connects the proved analytic decay to Mathlib's
uniform Fourier reconstruction theorem, rather than assuming a Chebyshev expansion.
-/

noncomputable section
namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib 
open Complex Set Metric Filter Polynomial Polynomial.Chebyshev
open scoped Topology ComplexConjugate Real

namespace Tengoku.Nlalib.NLAlib

open scoped Tengoku.Nlalib.NLAlib.TwoPi

/-- Pull back a complex function on the Bernstein ellipse to the additive circle.
Source: Trefethen, ATAP, Chapters 3 and 8 (`chebyshev-approx-analytic`, helper).-/
def chebyshevCircleFunction (F : ℂ → ℂ) (θ : AddCircle (2 * Real.pi)) : ℂ :=
  F (joukowski (AddCircle.fourier 1 θ))

/-- The pullback of a function continuous on the filled Bernstein ellipse is continuous.
Source: Trefethen, ATAP, Chapters 3 and 8 (`chebyshev-approx-analytic`, helper).
@isnad1 id=continuo.2h2v.s6.f32f6a037c36 from=translated src=- shape=305816eb vocab=69d2077e
-/
theorem continuous_chebyshevCircleFunction {F : ℂ → ℂ} {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hFc : ContinuousOn F (filledBernsteinEllipse ρ)) : Continuous (chebyshevCircleFunction F) := by
  have hnorm : ∀ θ : AddCircle (2 * Real.pi), ‖AddCircle.fourier 1 θ‖ = 1 :=
    fun θ => Circle.norm_coe _
  have hne : ∀ θ : AddCircle (2 * Real.pi), AddCircle.fourier 1 θ ≠ 0 := by
    intro θ
    exact norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
  have hJ : Continuous (fun θ : AddCircle (2 * Real.pi) => joukowski (AddCircle.fourier 1 θ)) := by
    unfold joukowski
    exact ((AddCircle.fourier 1).continuous.add ((AddCircle.fourier 1).continuous.inv₀ hne)).div_const 2
  exact hFc.comp_continuous hJ (fun θ =>
    joukowski_mem_filledBernsteinEllipse (by rw [hnorm]; exact ⟨le_rfl, hρ⟩))

/-- The circle pullback evaluated at a real angle is exactly `F(cos θ)`.
Source: Trefethen, ATAP, Chapters 3 and 8 (`chebyshev-approx-analytic`, helper).
@isnad1 id=eq.0h2v.s5.c0d71eade6d0 from=translated src=- shape=3b0bafaa vocab=3c23e134
-/
theorem chebyshevCircleFunction_coe_eq_cos (F : ℂ → ℂ) (θ : ℝ) :
    chebyshevCircleFunction F (θ : AddCircle (2 * Real.pi)) = F (Real.cos θ) := by
  rw [chebyshevCircleFunction, fourier_one_eq_circleMap]
  have hn : ‖circleMap (0 : ℂ) 1 θ‖ = 1 := by simp
  rw [joukowski_eq_re_of_norm_eq_one hn]
  congr 1
  simp [circleMap, Complex.exp_mul_I]

set_option backward.isDefEq.respectTransparency false in
/-- The nonnegative Fourier coefficient of the circle pullback equals its normalized
Joukowski contour coefficient, with the zeroth Chebyshev normalization not yet doubled.
Source: Trefethen, ATAP, Chapters 3 and 8 (`chebyshev-approx-analytic`, helper).
@isnad1 id=eq.0h2v.s7.402f87dbf7ae from=translated src=- shape=d084290f vocab=f820e3df
-/
theorem fourierCoeff_chebyshevCircleFunction_eq_circleIntegral (F : ℂ → ℂ) (k : ℕ) :
    AddCircle.fourierCoeff (chebyshevCircleFunction F) (k : ℤ) =
      (2 * Real.pi * I : ℂ)⁻¹ *
        (∮ w in C(0, 1), F (joukowski w) / w ^ (k + 1)) := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, circleIntegral]
  have heq : ∀ θ : ℝ,
      deriv (circleMap (0 : ℂ) 1) θ •
        (F (joukowski (circleMap 0 1 θ)) / circleMap 0 1 θ ^ (k + 1)) =
        I * (AddCircle.fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) •
          chebyshevCircleFunction F θ) := by
    intro θ
    rw [deriv_circleMap, ← fourier_one_eq_circleMap, AddCircle.fourier_neg,
      fourier_nat_eq_pow]
    have hn : ‖AddCircle.fourier 1 (θ : AddCircle (2 * Real.pi))‖ = 1 := Circle.norm_coe _
    have hz : AddCircle.fourier 1 (θ : AddCircle (2 * Real.pi)) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hn]; norm_num)
    rw [map_pow, ← Complex.inv_eq_conj hn, inv_pow, pow_succ]
    simp only [smul_eq_mul, chebyshevCircleFunction]
    field_simp
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul]
  simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  have hπ : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  field_simp

/-- The contour definition agrees exactly with the standard Fourier definition of the
Chebyshev coefficients, including the distinct zeroth normalization.
Source: Trefethen, ATAP, Chapters 3 and 8 (`chebyshev-coeff-analytic-decay`, helper).
@isnad1 id=eq.0h2v.s6.3d9e679e77a9 from=translated src=- shape=b3d41100 vocab=98cfcb90
-/
theorem chebyshevComplexCoeff_eq_fourierCoeff (F : ℂ → ℂ) (k : ℕ) :
    chebyshevComplexCoeff F k = (if k = 0 then (1 : ℂ) else 2) *
      AddCircle.fourierCoeff (chebyshevCircleFunction F) (k : ℤ) := by
  rw [chebyshevComplexCoeff, fourierCoeff_chebyshevCircleFunction_eq_circleIntegral]

/-- The circle pullback is even, by the inversion symmetry of the Joukowski transform.
Source: Trefethen, ATAP, Chapters 3 and 8 (`chebyshev-approx-analytic`, helper).
@isnad1 id=eq.0h2v.s7.351acbf048c5 from=translated src=- shape=f4b35deb vocab=b1d93861
-/
theorem chebyshevCircleFunction_neg (F : ℂ → ℂ) (θ : AddCircle (2 * Real.pi)) :
    chebyshevCircleFunction F (-θ) = chebyshevCircleFunction F θ := by
  simp only [chebyshevCircleFunction, AddCircle.fourier_one, AddCircle.toCircle_neg, Circle.coe_inv,
    joukowski_inv]

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
