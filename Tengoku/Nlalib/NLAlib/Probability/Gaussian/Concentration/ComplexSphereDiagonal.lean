import Tengoku.Nlalib.NLAlib.Probability.Gaussian.Basic.ComplexSphere
import Tengoku.Nlalib.NLAlib.Probability.Gaussian.Moments.ComplexExponentialSquare
import Tengoku.Nlalib.NLAlib.ForMathlib.Analysis.LogAffineMean
import Tengoku.Seed.Probability.Moments.Basic

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Native complex-sphere concentration for bounded diagonal forms

The normalized circular Gaussian law is used directly. An exact Gaussian
Laplace transform and finite log concavity give a dimension-dependent tail.
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
open MeasureTheory ProbabilityTheory Real Finset
namespace Tengoku.Nlalib.NLAlib
variable {n : Type*} [Fintype n]

/-- The real diagonal quadratic form of a complex vector.-/
def sphereDiagonalForm (d : n → ℝ) (b : n → ℂ) : ℝ :=
  ∑ i, d i * Complex.normSq (b i)

private theorem normSq_complexVector (z : n → ℂ) :
    ‖WithLp.toLp 2 z‖^2 = ∑ i, Complex.normSq (z i) := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Complex.normSq_eq_norm_sq]

/-- Radial normalization divides the diagonal quadratic form by the squared norm.
@isnad1 id=eq.0h3v.s6.ada304c78c27 from=translated src=- shape=272a29d8 vocab=13245b63
-/
theorem sphereDiagonalForm_normalize (d : n → ℝ) (z : n → ℂ) :
    sphereDiagonalForm d (normalizeComplexVector z) =
      sphereDiagonalForm d z / ‖WithLp.toLp 2 z‖^2 := by
  unfold sphereDiagonalForm
  simp only [normalizeComplexVector, Pi.smul_apply, Complex.normSq_eq_norm_sq,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A bounded diagonal form is bounded by the squared Euclidean vector norm.
@isnad1 id=le.1h3v.s6.e47e3ec22124 from=translated src=- shape=22549d48 vocab=3ca933df
-/
theorem sphereDiagonalForm_le_norm_sq (d : n → ℝ)
    (hd : ∀ i, d i ≤ 1) (b : n → ℂ) :
    sphereDiagonalForm d b ≤ ‖WithLp.toLp 2 b‖^2 := by
  rw [normSq_complexVector]
  apply Finset.sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_right (hd i) (Complex.normSq_nonneg (b i))).trans_eq (one_mul _)

/-- Constant diagonal forms are precisely a scalar times the squared vector norm.
@isnad1 id=eq.0h3v.s6.8a56f6ca05f2 from=translated src=- shape=295838ce vocab=2c82fb2f
-/
theorem sphereDiagonalForm_const (c : ℝ) (b : n → ℂ) :
    sphereDiagonalForm (fun _ => c) b = c*‖WithLp.toLp 2 b‖^2 := by
  rw [sphereDiagonalForm, normSq_complexVector, Finset.mul_sum]

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
