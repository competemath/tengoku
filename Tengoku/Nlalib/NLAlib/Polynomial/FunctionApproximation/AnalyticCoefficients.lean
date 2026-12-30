import Tengoku.Nlalib.NLAlib.Polynomial.FunctionApproximation.BernsteinEllipse

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/
/-!
# Chebyshev coefficient decay from a holomorphic Bernstein ellipse

Cauchy–Goursat moves the Joukowski coefficient contour from the unit circle to the outer
ellipse parameter circle. The circle-integral norm estimate gives the sharp geometric
coefficient bound. Every analyticity assumption refers to the original function on the
filled Bernstein ellipse; coefficient decay is derived rather than assumed.
-/

noncomputable section
namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib 
open Complex Set Metric Filter
open scoped Topology

namespace Tengoku.Nlalib.NLAlib

/-- Complex Chebyshev coefficients in their Joukowski contour form. The zeroth coefficient
has normalization `1/(2πi)`; positive coefficients have normalization `1/(πi)`.
Source: Trefethen, ATAP, Chapter 8, Theorem 8.1 (`chebyshev-coeff-analytic-decay`).-/
def chebyshevComplexCoeff (F : ℂ → ℂ) (k : ℕ) : ℂ :=
  (if k = 0 then (1 : ℂ) else 2) * ((2 * Real.pi * I : ℂ)⁻¹ *
    (∮ w in C(0, 1), F (joukowski w) / w ^ (k + 1)))

/-- The real Chebyshev coefficients are the real parts of the standard contour coefficients.
For a function real on `[-1,1]` these are the usual real Chebyshev expansion coefficients.
Source: Trefethen, ATAP, Chapter 8, Theorem 8.1 (`chebyshev-coeff-analytic-decay`).-/
def chebyshevAnalyticCoeff (F : ℂ → ℂ) (k : ℕ) : ℝ := (chebyshevComplexCoeff F k).re

/-- A open-ellipse bound is necessarily nonnegative, since the ellipse contains zero.
Source: Trefethen, ATAP, Chapter 8; helper for analytic coefficient and SLQ rates.
@isnad1 id=le.2h3v.s5.6d6e1f8424d0 from=translated src=- shape=b51884ef vocab=ef02629c
-/
theorem nonneg_of_norm_le_on_open_bernsteinEllipse {F : ℂ → ℂ} {ρ M : ℝ} (hρ : 1 < ρ)
    (hM : ∀ z ∈ openBernsteinEllipse ρ, ‖F z‖ ≤ M) : 0 ≤ M := by
  have hz : (0 : ℂ) ∈ openBernsteinEllipse ρ :=
    filledBernsteinEllipse_subset_openBernsteinEllipse (r := 1) hρ hρ
      (ofReal_mem_filledBernsteinEllipse (ρ := 1) le_rfl (by norm_num : (0 : ℝ) ∈ Icc (-1) 1))
  exact (norm_nonneg _).trans (hM 0 hz)

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
