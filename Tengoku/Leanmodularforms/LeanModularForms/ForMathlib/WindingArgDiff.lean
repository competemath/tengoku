/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.GeneralizedWindingNumber
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.WindingInteger

/-!
# Winding number via continuous arg lift

For a closed piecewise C¹ path `γ` avoiding a point `w` (with positive distance), the
generalized winding number of `γ` around `w` equals `(θ(1) - θ(0)) / (2π)`, where
`θ : ℝ → ℝ` is the continuous arg lift along `γ - w` from
`Complex.exists_continuous_arg_lift_of_avoids` (W-1).

## Strategy

Choose a partition `s_j = j/N` of `[0, 1]` fine enough that on each `[s_j, s_{j+1}]`,
the ratio `(γ(t) - w) / (γ(s_j) - w)` lies in `Complex.slitPlane`. On each segment,
`Complex.log((γ(t) - w) / (γ(s_j) - w))` is a continuously differentiable primitive of
`γ'(t)/(γ(t) - w)` (chain rule + `HasDerivAt.clog_real`). Apply the FTC variant with
countable exception set (`MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le`)
on each segment, and sum via `intervalIntegral.sum_integral_adjacent_intervals`.

## Main results

* `Complex.contourIntegral_inv_eq_sum_log_segRatio` — the contour integral of
  `(z - w)⁻¹` along `γ` equals a sum of complex logs of segment ratios.
-/
namespace Tengoku.Leanmodularforms end Tengoku.Leanmodularforms open Tengoku.Leanmodularforms
open Set Filter Topology MeasureTheory Complex
open scoped Interval

noncomputable section

namespace Complex

variable {x y : ℂ}

/-- **Contour integral as a sum of segment logs.** For γ : PiecewiseC1Path with γ avoiding
w (positive distance), choose any monotone partition `s : ℕ → ℝ` of `[0, 1]` such that
each segment ratio lies in `slitPlane`. Then the contour integral telescopes through
`Complex.log`.
@isnad1 id=eq.7h6v.s9.faa959b37e48 from=translated src=- shape=c7ad0983 vocab=86a3a89a
-/
theorem contourIntegral_inv_eq_sum_log_segRatio
    (γ : PiecewiseC1Path x y) {w : ℂ}
    {N : ℕ} {s : ℕ → ℝ}
    (hs_zero : s 0 = 0) (hs_N : s N = 1) (hs_mono : Monotone s)
    (hs_in : ∀ j ≤ N, s j ∈ Icc (0 : ℝ) 1)
    (h_avoid : ∀ j ≤ N, γ.toPath.extend (s j) - w ≠ 0)
    (h_slit : ∀ j, j < N → ∀ t ∈ Icc (s j) (s (j + 1)),
      (γ.toPath.extend t - w) / (γ.toPath.extend (s j) - w) ∈ Complex.slitPlane)
    (h_int : IntervalIntegrable
      (fun t => deriv γ.toPath.extend t / (γ.toPath.extend t - w))
      MeasureTheory.volume 0 1) :
    γ.contourIntegral (fun z => (z - w)⁻¹) =
      ∑ j ∈ Finset.range N,
        Complex.log ((γ.toPath.extend (s (j + 1)) - w) /
          (γ.toPath.extend (s j) - w)) := by
  have h_eq_int : γ.contourIntegral (fun z => (z - w)⁻¹) =
      ∫ t in (0 : ℝ)..1, deriv γ.toPath.extend t / (γ.toPath.extend t - w) := by
    rw [PiecewiseC1Path.contourIntegral]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    change (γ.toPath.extend t - w)⁻¹ * deriv γ.toPath.extend t =
         deriv γ.toPath.extend t / (γ.toPath.extend t - w)
    rw [div_eq_mul_inv, mul_comm]
  rw [h_eq_int]
  have h_int_seg : ∀ k < N, IntervalIntegrable
      (fun t => deriv γ.toPath.extend t / (γ.toPath.extend t - w))
      MeasureTheory.volume (s k) (s (k + 1)) := by
    intro k hk
    refine h_int.mono_set ?_
    rw [uIcc_of_le (zero_le_one' ℝ), uIcc_of_le (hs_mono (Nat.le_succ k))]
    exact Icc_subset_Icc (hs_in k hk.le).1 (hs_in (k + 1) hk).2
  rw [show (0 : ℝ) = s 0 from hs_zero.symm, show (1 : ℝ) = s N from hs_N.symm,
      ← intervalIntegral.sum_integral_adjacent_intervals h_int_seg]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hγ_diff : ∀ t ∈ Ioo (s j) (s (j + 1)) \ (γ.partition : Set ℝ),
      HasDerivAt γ.toPath.extend (deriv γ.toPath.extend t) t := fun t ht =>
    (γ.differentiable_off_extend t
      ⟨(hs_in j hj.le).1.trans_lt ht.1.1,
       ht.1.2.trans_le (hs_in (j + 1) hj).2⟩ ht.2).hasDerivAt
  exact segment_log_FTC (hs_mono (Nat.le_succ j)) γ.partition.countable_toSet
    γ.toPath.continuous_extend.continuousOn hγ_diff (h_avoid j hj.le) (h_slit j hj)
    (h_int_seg j hj)

/-- **Real-imaginary decomposition of contour integral.** Under the same fine-partition
hypotheses, the contour integral splits as `↑(log‖γ 1 - w‖ - log‖γ 0 - w‖) + I · ↑(sum
of imaginary parts of segment logs)`.
@isnad1 id=eq.7h6v.s10.8f1157b2e4b0 from=translated src=- shape=8de76609 vocab=1b088485
-/
theorem contourIntegral_inv_decomp
    (γ : PiecewiseC1Path x y) {w : ℂ}
    {N : ℕ} {s : ℕ → ℝ}
    (hs_zero : s 0 = 0) (hs_N : s N = 1) (hs_mono : Monotone s)
    (hs_in : ∀ j ≤ N, s j ∈ Icc (0 : ℝ) 1)
    (h_avoid : ∀ j ≤ N, γ.toPath.extend (s j) - w ≠ 0)
    (h_slit : ∀ j, j < N → ∀ t ∈ Icc (s j) (s (j + 1)),
      (γ.toPath.extend t - w) / (γ.toPath.extend (s j) - w) ∈ Complex.slitPlane)
    (h_int : IntervalIntegrable
      (fun t => deriv γ.toPath.extend t / (γ.toPath.extend t - w))
      MeasureTheory.volume 0 1) :
    γ.contourIntegral (fun z => (z - w)⁻¹) =
      ((Real.log ‖γ.toPath.extend 1 - w‖ - Real.log ‖γ.toPath.extend 0 - w‖ : ℝ) : ℂ) +
      Complex.I *
        ((∑ j ∈ Finset.range N,
            (Complex.log ((γ.toPath.extend (s (j + 1)) - w) /
                          (γ.toPath.extend (s j) - w))).im : ℝ) : ℂ) := by
  rw [contourIntegral_inv_eq_sum_log_segRatio γ hs_zero hs_N hs_mono hs_in h_avoid h_slit h_int]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    rw [Complex.re_sum]
    calc ∑ j ∈ Finset.range N,
            (Complex.log ((γ.toPath.extend (s (j + 1)) - w) /
                          (γ.toPath.extend (s j) - w))).re
        = ∑ j ∈ Finset.range N,
            (Real.log ‖γ.toPath.extend (s (j + 1)) - w‖ -
             Real.log ‖γ.toPath.extend (s j) - w‖) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_range] at hj
          rw [Complex.log_re, norm_div,
              Real.log_div (norm_ne_zero_iff.mpr (h_avoid (j + 1) hj))
                (norm_ne_zero_iff.mpr (h_avoid j hj.le))]
      _ = Real.log ‖γ.toPath.extend (s N) - w‖ -
            Real.log ‖γ.toPath.extend (s 0) - w‖ :=
          Finset.sum_range_sub (fun j => Real.log ‖γ.toPath.extend (s j) - w‖) N
      _ = _ := by rw [hs_N, hs_zero]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, zero_add, one_mul]
    exact Complex.im_sum _ _

/-- For a Lipschitz `γ` avoiding `w` with positive distance, the integrand
`γ'(t)/(γ(t) − w)` is interval-integrable on `[0, 1]`.
@isnad1 id=interval.3h6v.s8.b2332ee91e0a from=translated src=- shape=4b37f76f vocab=fd1bee30
-/
theorem intervalIntegrable_div_lipschitz
    (γ : PiecewiseC1Path x y) {w : ℂ}
    {δ : ℝ} (hδ_pos : 0 < δ)
    (h_dist_lb : ∀ t ∈ Icc (0 : ℝ) 1, δ ≤ ‖γ.toPath.extend t - w‖)
    {K : NNReal} (hLip : LipschitzWith K γ.toPath.extend) :
    IntervalIntegrable
      (fun t => deriv γ.toPath.extend t / (γ.toPath.extend t - w))
      MeasureTheory.volume 0 1 := by
  have h_deriv_int : IntervalIntegrable (deriv γ.toPath.extend)
      MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)]
    exact MeasureTheory.Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
      (stronglyMeasurable_deriv _).aestronglyMeasurable
      (ae_restrict_of_ae (Filter.Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hLip))
  have h_avoid : ∀ t ∈ Icc (0 : ℝ) 1, γ.toPath.extend t - w ≠ 0 := fun t ht heq => by
    have := h_dist_lb t ht
    rw [heq, norm_zero] at this
    linarith
  have h_cont : ContinuousOn (fun t => (γ.toPath.extend t - w)⁻¹) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le (zero_le_one' ℝ)]
    exact (γ.toPath.continuous_extend.continuousOn.sub continuousOn_const).inv₀ h_avoid
  simp_rw [div_eq_mul_inv]
  exact h_deriv_int.mul_continuousOn h_cont

end Complex

end
-- Tengoku: root names of this library moved to Tengoku.Leanmodularforms so they do not collide with other libraries (generated)
