/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.InteriorWinding
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.SegmentAnalysis
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.ArcFTCAtI

/-!
# Interior Contour Integral = -2πi

For `z` in the strict interior of the fundamental domain (`‖z‖ > 1`, `|Re z| < 1/2`,
`0 < Im z < H`), the contour integral of `(w - z)⁻¹` around the FD boundary equals
`-(2 * π * I)`.

## Strategy

On segments 1 and 5, `γ(t) - z` stays in the slit plane (positive real / imaginary part).
On segment 4, `-(γ(t) - z)` has positive real part. On the arc (segments 2-3), we
case-split on `z.re`: when `z.re ≤ 0`, `γ(t) - z ∈ slitPlane`; when `z.re > 0`,
`-(γ(t) - z) ∈ slitPlane`. The branch correction from segment 4 is `-2πi`.

## Main results

* `fdBoundary_contourIntegral_interior_eq`
* `fdBoundaryPC1Path_contourIntegral_interior_eq`
* `fdBoundary_interior_winding_complete`
-/
namespace Tengoku.Leanmodularforms end Tengoku.Leanmodularforms open Tengoku.Leanmodularforms
open Complex MeasureTheory Set Filter Topology
open scoped Real Interval

noncomputable section

/--
@isnad1 id=lt.3h1v.s6.e159ecdf53ec from=translated src=- shape=100c0d6f vocab=23878b0b
-/
theorem _root_.Tengoku.Leanmodularforms.im_gt_sqrt3_div_two_of_interior {z : ℂ}
    (hz_norm : 1 < ‖z‖) (hz_re : |z.re| < 1/2) (hz_im : 0 < z.im) :
    Real.sqrt 3 / 2 < z.im := by
  have hnsq := Complex.one_lt_normSq_iff.mpr hz_norm
  simp only [Complex.normSq_apply] at hnsq
  have h_resq : z.re ^ 2 < 1/4 := by
    nlinarith [sq_abs z.re, abs_nonneg z.re]
  have h_imsq : (Real.sqrt 3 / 2) ^ 2 < z.im ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (3:ℝ) ≥ 0).le]
    norm_num
    nlinarith
  nlinarith [sq_nonneg (z.im - Real.sqrt 3 / 2)]

private def ref1 (z : ℂ) (H : ℝ) (t : ℝ) : ℂ :=
  (1/2 - z.re : ℝ) + (H - 5 * t * (H - Real.sqrt 3 / 2) - z.im : ℝ) * I

private def ref5 (z : ℂ) (H : ℝ) (t : ℝ) : ℂ :=
  (5 * t - 9/2 - z.re : ℝ) + (H - z.im : ℝ) * I

private def ref4n (z : ℂ) (H : ℝ) (t : ℝ) : ℂ :=
  (z.re + 1/2 : ℝ) +
    (z.im - Real.sqrt 3 / 2 - (5 * t - 3) * (H - Real.sqrt 3 / 2) : ℝ) * I

private def arcRef (z : ℂ) (t : ℝ) : ℂ := exp (↑(fdArcAngle t) * I) - z

end
-- Tengoku: root names of this library moved to Tengoku.Leanmodularforms so they do not collide with other libraries (generated)
