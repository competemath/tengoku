import Tengoku.Nlalib.NLAlib.ForMathlib.Analysis.FourierCircle
import Tengoku.Seed.Algebra.BigOperators.Intervals
import Tengoku.Seed.MeasureTheory.Measure.Haar.Unique

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Positive Fejér kernels on the circle

The squared norm of a finite character sum is the sum of the finite Dirichlet
kernels. Its normalized form is nonnegative and has Haar integral one.
-/

noncomputable section
namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib 
open Complex Finset MeasureTheory
open scoped Real ComplexConjugate

namespace Tengoku.Nlalib.NLAlib

open scoped Tengoku.Nlalib.NLAlib.TwoPi

/-- The real Dirichlet kernel with frequencies from `-n` through `n`.
Source: finite Fourier sums; helper for `fejer-chebyshev-means`.-/
def dirichletCircleKernel (n : ℕ) (t : AddCircle (2 * Real.pi)) : ℝ :=
  1 + 2 * ∑ k ∈ range n, (AddCircle.fourier ((k + 1 : ℕ) : ℤ) t).re

/-- The normalized nonnegative Fejér kernel is the squared finite character sum.
Source: Fejér's finite kernel identity, ATAP Exercise 6.6.-/
def fejerCircleKernel (n : ℕ) (t : AddCircle (2 * Real.pi)) : ℝ :=
  (n + 1 : ℝ)⁻¹ * Complex.normSq (∑ j ∈ range (n + 1), AddCircle.fourier (j : ℤ) t)

/-- The cross term in extending a character sum is the next finite cosine sum.
Source: finite Fourier characters; helper for `fejer-chebyshev-means`.
@isnad1 id=eq.0h2v.s9.e852880628af from=translated src=- shape=0524974f vocab=d94b0ff6
-/
theorem re_sum_fourier_mul_conj_eq_sum (n : ℕ) (t : AddCircle (2 * Real.pi)) :
    ((∑ j ∈ range n, AddCircle.fourier (j : ℤ) t) * conj (AddCircle.fourier (n : ℤ) t)).re =
      ∑ j ∈ range n, (AddCircle.fourier ((j + 1 : ℕ) : ℤ) t).re := by
  rw [sum_mul, Complex.re_sum]
  have hterm : ∀ j ∈ range n,
      (AddCircle.fourier (j : ℤ) t * conj (AddCircle.fourier (n : ℤ) t)).re =
        (AddCircle.fourier (((n - 1 - j) + 1 : ℕ) : ℤ) t).re := by
    intro j hj
    have hjn : j < n := mem_range.mp hj
    rw [← AddCircle.fourier_neg, ← AddCircle.fourier_add]
    have hidx : (j : ℤ) + -(n : ℤ) = -(((n - 1 - j) + 1 : ℕ) : ℤ) := by
      omega
    rw [hidx, AddCircle.fourier_neg, Complex.conj_re]
  rw [sum_congr rfl hterm]
  exact sum_range_reflect (fun j => (AddCircle.fourier ((j + 1 : ℕ) : ℤ) t).re) n

/-- A squared finite Fourier sum equals the sum of successive Dirichlet kernels.
Source: Fejér's finite kernel identity, ATAP Exercise 6.6;
operator rederivations `polyseries:fejerkernel`.
@isnad1 id=eq.0h2v.s8.1803d7b40510 from=translated src=- shape=05592fb1 vocab=b3aebb53
-/
theorem normSq_sum_fourier_eq_sum_dirichletCircleKernel (n : ℕ)
    (t : AddCircle (2 * Real.pi)) :
    Complex.normSq (∑ j ∈ range n, AddCircle.fourier (j : ℤ) t) =
      ∑ m ∈ range n, dirichletCircleKernel m t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Complex.normSq_add, ih, sum_range_succ,
      re_sum_fourier_mul_conj_eq_sum]
    have hn : Complex.normSq (AddCircle.fourier (n : ℤ) t) = 1 := by
      rw [Complex.normSq_eq_norm_sq, show ‖AddCircle.fourier (n : ℤ) t‖ = (1 : ℝ) from Circle.norm_coe _]
      norm_num
    rw [hn]
    simp only [dirichletCircleKernel]
    ring

/-- The positive Fejér kernel is the average of the finite Dirichlet kernels.
Source: Fejér's finite kernel identity, ATAP Exercise 6.6.
@isnad1 id=eq.0h2v.s6.4ab548969775 from=translated src=- shape=449d1160 vocab=dc577420
-/
theorem fejerCircleKernel_eq_avg_dirichlet (n : ℕ) (t : AddCircle (2 * Real.pi)) :
    fejerCircleKernel n t = (n + 1 : ℝ)⁻¹ * ∑ m ∈ range (n + 1), dirichletCircleKernel m t := by
  rw [fejerCircleKernel, normSq_sum_fourier_eq_sum_dirichletCircleKernel]

/-- The Fejér kernel is nonnegative at every circle argument.
Source: Fejér's squared-norm formula, ATAP Exercise 6.6.
@isnad1 id=le.0h2v.s5.fc531a87ac43 from=translated src=- shape=20feb81d vocab=d083183d
-/
theorem fejerCircleKernel_nonneg (n : ℕ) (t : AddCircle (2 * Real.pi)) :
    0 ≤ fejerCircleKernel n t := by
  unfold fejerCircleKernel
  exact mul_nonneg (inv_nonneg.mpr (by positivity)) (Complex.normSq_nonneg _)

/-- Every finite Dirichlet kernel is continuous on the circle.
Source: finite Fourier characters; helper for `fejer-chebyshev-means`.
@isnad1 id=continuo.0h1v.s5.87fcd84552d0 from=translated src=- shape=9d667129 vocab=156d964d
-/
theorem continuous_dirichletCircleKernel (n : ℕ) : Continuous (dirichletCircleKernel n) := by
  unfold dirichletCircleKernel
  fun_prop

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
