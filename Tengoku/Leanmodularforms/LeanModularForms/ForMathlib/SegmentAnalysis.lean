/-
Copyright (c) 2024. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.FDBoundaryPath
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.ArcFTCLimit
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.SegmentFTC

/-!
# Segment FTC and Integrability for FD Boundary Segments

This file proves integrability and FTC for the log-derivative integrand
`(γ(t) - z₀)⁻¹ * γ'(t)` along each of the 5 segments of the fundamental domain
boundary, for the crossing point `z₀ = i`.

## Strategy

For each segment, we define a smooth reference function that equals
`fdBoundaryFun H t - I` on the segment. Since each reference is `ContDiff ℝ ⊤`
and nonvanishing (checked via the real or imaginary part), the log-derivative
integrand is continuous and hence integrable. These are combined across segments
via `IntervalIntegrable.trans` and transferred to the `PiecewiseC1Path` via
ae-equality.

## Main results

### Per-segment integrability

* `fdBoundary_seg1_intervalIntegrable_I` — seg1 `[0, a]` for `a ≤ 1/5`
* `seg2_intervalIntegrable_I` — seg2 `[1/5, a]` for `a < 2/5`
* `seg3_intervalIntegrable_I` — seg3 `[a, 3/5]` for `2/5 < a`
* `seg4_full_intervalIntegrable_I` — seg4 `[3/5, 4/5]`
* `seg5_full_intervalIntegrable_I` — seg5 `[4/5, 1]`

### Combined integrability (fills `hint_left`/`hint_right` in `ArcFTCHyp`)

* `fdBoundary_integrable_left_of_I` — integrability on `[0, 2/5 - δ]`
* `fdBoundary_integrable_right_of_I` — integrability on `[2/5 + δ, 1]`

### FTC

* `seg1_ftc_I` — FTC on seg1 (slitPlane)
* `seg5_ftc_I` — FTC on seg5 (slitPlane)

### Transfer and assembly

* `transfer_integrability` — from `fdBoundaryFun` to `γ.toPath.extend`
* `transfer_integral` — integral equality transfer
* `arcFTCHyp_atI` — complete `ArcFTCHyp` at `i`
-/
namespace Tengoku.Leanmodularforms end Tengoku.Leanmodularforms open Tengoku.Leanmodularforms
open Complex MeasureTheory Set Filter Topology
open scoped Real Interval

noncomputable section

private lemma transfer_integrand_ae {H : ℝ} (z : ℂ) {a b : ℝ} (hab : a ≤ b)
    (ha : 0 ≤ a) (hb : b ≤ 1)
    {γ : PiecewiseC1Path (fdStart H) (fdStart H)}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ.toPath.extend t = fdBoundaryFun H t) :
    ∀ᵐ t, t ∈ Ι a b → (fdBoundaryFun H t - z)⁻¹ * deriv (fdBoundaryFun H) t =
      (γ.toPath.extend t - z)⁻¹ * deriv γ.toPath.extend t := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with t ht_ne_b ht_mem
  rw [uIoc_of_le hab] at ht_mem
  have ht01 : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [ht_mem.1],
     by linarith [ht_mem.2.lt_of_ne fun h => ht_ne_b (mem_singleton_iff.mpr h)]⟩
  have hev : γ.toPath.extend =ᶠ[𝓝 t] fdBoundaryFun H :=
    eventually_of_mem (Ioo_mem_nhds ht01.1 ht01.2) fun s hs =>
      hγ s (Ioo_subset_Icc_self hs)
  rw [← hγ t (Ioo_subset_Icc_self ht01), ← hev.deriv_eq]

/-- Transfer integrability from `fdBoundaryFun`-based to `γ`-based integrand.
@isnad1 id=interval.5h5v.s8.57d7b1f67612 from=translated src=- shape=e15c763c vocab=40e605c7
-/
theorem _root_.Tengoku.Leanmodularforms.transfer_integrability {H : ℝ} (z : ℂ) {a b : ℝ}
    (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ 1)
    {γ : PiecewiseC1Path (fdStart H) (fdStart H)}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ.toPath.extend t = fdBoundaryFun H t)
    (hint : IntervalIntegrable
      (fun t => (fdBoundaryFun H t - z)⁻¹ * deriv (fdBoundaryFun H) t) volume a b) :
    IntervalIntegrable
      (fun t => (γ.toPath.extend t - z)⁻¹ * deriv γ.toPath.extend t) volume a b := by
  apply hint.congr_ae
  rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  exact transfer_integrand_ae z hab ha hb hγ

/-- Transfer integral equality from `fdBoundaryFun`-based to `γ`-based integrand.
@isnad1 id=eq.4h5v.s8.ca65f8f9ce5b from=translated src=- shape=b85d4501 vocab=a082c167
-/
theorem _root_.Tengoku.Leanmodularforms.transfer_integral {H : ℝ} (z : ℂ) {a b : ℝ}
    (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ 1)
    {γ : PiecewiseC1Path (fdStart H) (fdStart H)}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ.toPath.extend t = fdBoundaryFun H t) :
    ∫ t in a..b, (γ.toPath.extend t - z)⁻¹ * deriv γ.toPath.extend t =
    ∫ t in a..b, (fdBoundaryFun H t - z)⁻¹ * deriv (fdBoundaryFun H) t :=
  intervalIntegral.integral_congr_ae <| (transfer_integrand_ae z hab ha hb hγ).mono
    fun _ h hI => (h hI).symm

private def ref_seg1_I (H : ℝ) (t : ℝ) : ℂ :=
  1/2 + (↑H - 1 - 5 * ↑t * (↑H - ↑(Real.sqrt 3) / 2)) * I

private lemma ref_seg1_I_contDiff (H : ℝ) : ContDiff ℝ ⊤ (ref_seg1_I H) := by
  unfold ref_seg1_I
  exact contDiff_const.add
    ((contDiff_const.sub
      ((contDiff_const.mul ofRealCLM.contDiff).mul contDiff_const)).mul
      contDiff_const)

private lemma ref_seg1_I_slitPlane (H : ℝ) (t : ℝ) : ref_seg1_I H t ∈ slitPlane :=
  mem_slitPlane_iff.mpr <| .inl <| by
    simp only [ref_seg1_I, add_re, ofReal_re, mul_re, sub_re, ofReal_im, I_re, I_im,
      mul_zero, sub_zero, div_ofNat]
    norm_num

private lemma fdBoundary_sub_I_eq_ref_seg1 (H : ℝ) (t : ℝ) (ht : t ≤ 1/5) :
    fdBoundaryFun H t - I = ref_seg1_I H t := by
  simp only [fdBoundaryFun, ht, ite_true, ref_seg1_I]
  ring

private lemma fdBoundary_sub_I_eventuallyEq_ref_seg1 (H : ℝ) {t : ℝ} (ht : t < 1/5) :
    (fun s => fdBoundaryFun H s - I) =ᶠ[𝓝 t] ref_seg1_I H :=
  eventually_of_mem (Iio_mem_nhds ht) fun s (hs : s < 1/5) =>
    fdBoundary_sub_I_eq_ref_seg1 H s hs.le

private def ref_seg4_I (H : ℝ) (t : ℝ) : ℂ :=
  -1/2 + (↑(Real.sqrt 3) / 2 - 1 + (5 * ↑t - 3) * (↑H - ↑(Real.sqrt 3) / 2)) * I

private lemma ref_seg4_I_contDiff (H : ℝ) : ContDiff ℝ ⊤ (ref_seg4_I H) := by
  unfold ref_seg4_I
  exact contDiff_const.add
    ((contDiff_const.add
      (((contDiff_const.mul ofRealCLM.contDiff).sub contDiff_const).mul
        contDiff_const)).mul contDiff_const)

private lemma ref_seg4_I_ne_zero (H : ℝ) (t : ℝ) : ref_seg4_I H t ≠ 0 := fun h => by
  have hre : (ref_seg4_I H t).re = -1/2 := by
    simp only [ref_seg4_I, add_re, mul_re, sub_re, ofReal_re, ofReal_im, I_re, I_im, neg_re,
      one_re, div_ofNat]
    norm_num
  rw [h] at hre
  norm_num at hre

private lemma fdBoundary_sub_I_eventuallyEq_ref_seg4 (H : ℝ) {t : ℝ}
    (ht3 : 3/5 < t) (ht4 : t < 4/5) :
    (fun s => fdBoundaryFun H s - I) =ᶠ[𝓝 t] ref_seg4_I H :=
  eventually_of_mem
    (inter_mem (Ioi_mem_nhds ht3) (Iio_mem_nhds ht4))
    fun s ⟨hs3, hs4⟩ => by
      rw [mem_Ioi] at hs3
      rw [mem_Iio] at hs4
      simp only [fdBoundaryFun, show ¬s ≤ 1/5 from by linarith,
        show ¬s ≤ 2/5 from by linarith, show ¬s ≤ 3/5 from by linarith,
        show s ≤ 4/5 from by linarith, ite_true, ite_false, ref_seg4_I]
      ring

private def ref_seg5_I (H : ℝ) (t : ℝ) : ℂ := (5 * ↑t - 9/2) + (↑H - 1) * I

private lemma ref_seg5_I_contDiff (H : ℝ) : ContDiff ℝ ⊤ (ref_seg5_I H) := by
  unfold ref_seg5_I
  exact ((contDiff_const.mul ofRealCLM.contDiff).sub contDiff_const).add contDiff_const

private lemma ref_seg5_I_slitPlane (H : ℝ) (hH : 1 < H) (t : ℝ) :
    ref_seg5_I H t ∈ slitPlane :=
  mem_slitPlane_iff.mpr <| .inr <| by
    simp only [ref_seg5_I, add_im, mul_im, sub_im, ofReal_re, ofReal_im, I_re, I_im]
    norm_num
    linarith

private lemma ref_seg5_I_ne_zero (H : ℝ) (hH : 1 < H) (t : ℝ) : ref_seg5_I H t ≠ 0 :=
  slitPlane_ne_zero (ref_seg5_I_slitPlane H hH t)

private lemma fdBoundary_sub_I_eq_ref_seg5 (H : ℝ) (t : ℝ) (ht : 4/5 < t) :
    fdBoundaryFun H t - I = ref_seg5_I H t := by
  simp only [fdBoundaryFun, show ¬t ≤ 1/5 from by linarith,
    show ¬t ≤ 2/5 from by linarith, show ¬t ≤ 3/5 from by linarith,
    show ¬t ≤ 4/5 from by linarith, ite_false, ref_seg5_I]
  ring

private lemma fdBoundary_sub_I_eventuallyEq_ref_seg5 (H : ℝ) {t : ℝ} (ht : 4/5 < t) :
    (fun s => fdBoundaryFun H s - I) =ᶠ[𝓝 t] ref_seg5_I H :=
  eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 4/5 < s) =>
    fdBoundary_sub_I_eq_ref_seg5 H s hs

private def arcIntegrand_I (t : ℝ) : ℂ :=
  (exp (↑(fdArcAngle t) * I) - I)⁻¹ *
    (↑(5 * Real.pi / 6) * I * exp (↑(fdArcAngle t) * I))

/-- Pointwise equality: `(f(t) - z)⁻¹ * f'(t) = deriv(f - z)(t) / (f(t) - z)`.-/
private lemma integrand_form_eq (f : ℝ → ℂ) (z : ℂ) (t : ℝ) :
    (f t - z)⁻¹ * deriv f t = deriv (fun s => f s - z) t / (f t - z) := by
  rw [show (fun s => f s - z) = (fun s => f s + (-z)) from by ext; ring,
    deriv_add_const, div_eq_mul_inv, mul_comm]

/-- Integrability + FTC on seg1 `[0, a]` for `a ≤ 1/5`, shifted by `I`.
@isnad1 id=and.2h2v.s8.32d2386b1e92 from=translated src=- shape=966557c2 vocab=f079a61f
-/
theorem _root_.Tengoku.Leanmodularforms.seg1_ftc_I (H : ℝ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/5) :
    IntervalIntegrable (fun t => deriv (fun s => fdBoundaryFun H s - I) t /
      (fdBoundaryFun H t - I)) volume 0 a ∧
    ∫ t in (0 : ℝ)..a, deriv (fun s => fdBoundaryFun H s - I) t /
      (fdBoundaryFun H t - I) =
      Complex.log (fdBoundaryFun H a - I) - Complex.log (fdBoundaryFun H 0 - I) :=
  LogDerivFTC.ftc_log_pieceFM ha
    (ref_seg1_I_contDiff H).continuous.continuousOn
    (fun t _ => ((ref_seg1_I_contDiff H).differentiable (by norm_num)).differentiableAt)
    ((ref_seg1_I_contDiff H).continuous_deriv le_top).continuousOn
    (fun t _ => ref_seg1_I_slitPlane H t)
    (fun t ht => ⟨fdBoundary_sub_I_eq_ref_seg1 H t (by linarith [ht.2]),
      (fdBoundary_sub_I_eventuallyEq_ref_seg1 H (by linarith [ht.2])).deriv_eq⟩)
    (fdBoundary_sub_I_eq_ref_seg1 H 0 (by norm_num))
    (fdBoundary_sub_I_eq_ref_seg1 H a ha')

/-- Integrability in the standard form on seg1.
@isnad1 id=interval.2h2v.s7.9ce679cc7aeb from=translated src=- shape=db39c143 vocab=554e32b3
-/
theorem _root_.Tengoku.Leanmodularforms.fdBoundary_seg1_intervalIntegrable_I (H : ℝ) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1/5) :
    IntervalIntegrable
      (fun t => (fdBoundaryFun H t - I)⁻¹ * deriv (fdBoundaryFun H) t) volume 0 a :=
  (seg1_ftc_I H ha ha').1.congr fun t _ => (integrand_form_eq (fdBoundaryFun H) I t).symm

private lemma refSeg_intervalIntegrable_aux (H : ℝ) (g : ℝ → ℂ) {α β : ℝ} (hαβ : α ≤ β)
    (hcd : ContDiff ℝ ⊤ g) (hne : ∀ t, g t ≠ 0)
    (hev : ∀ t ∈ Ioo α β, (fun s => fdBoundaryFun H s - I) =ᶠ[𝓝 t] g) :
    IntervalIntegrable
      (fun t => (fdBoundaryFun H t - I)⁻¹ * deriv (fdBoundaryFun H) t) volume α β := by
  have hint_ref : IntervalIntegrable
      (fun t => (g t)⁻¹ * deriv g t) volume α β :=
    ((hcd.continuous.inv₀ hne).mul (hcd.continuous_deriv le_top)).continuousOn.intervalIntegrable
  apply hint_ref.congr_ae
  rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton β)] with t ht_ne ht_mem
  rw [uIoc_of_le hαβ] at ht_mem
  have htαβ : t ∈ Ioo α β :=
    ⟨ht_mem.1, ht_mem.2.lt_of_ne fun h => ht_ne (mem_singleton_iff.mpr h)⟩
  change (g t)⁻¹ * deriv g t = (fdBoundaryFun H t - I)⁻¹ * deriv (fdBoundaryFun H) t
  have := hev t htαβ
  rw [← this.self_of_nhds, ← this.deriv_eq]
  simp [deriv_sub_const]

/-- Integrability on seg4 `[3/5, 4/5]`, shifted by `I`.
Uses the globally nonvanishing reference `ref_seg4_I` (Re = -1/2 ≠ 0).
@isnad1 id=interval.0h1v.s7.db9916fd7979 from=translated src=- shape=50aa83b0 vocab=03dedc05
-/
theorem _root_.Tengoku.Leanmodularforms.seg4_full_intervalIntegrable_I (H : ℝ) :
    IntervalIntegrable
      (fun t => (fdBoundaryFun H t - I)⁻¹ * deriv (fdBoundaryFun H) t) volume (3/5) (4/5) :=
  refSeg_intervalIntegrable_aux H (ref_seg4_I H) (by norm_num) (ref_seg4_I_contDiff H)
    (ref_seg4_I_ne_zero H) fun _ ht => fdBoundary_sub_I_eventuallyEq_ref_seg4 H ht.1 ht.2

/-- Integrability on seg5 `[4/5, 1]`, shifted by `I`.
Uses the globally nonvanishing reference `ref_seg5_I` (Im = H-1 > 0).
@isnad1 id=interval.1h1v.s7.88e44f0575ab from=translated src=- shape=f0eab4ac vocab=165cbf10
-/
theorem _root_.Tengoku.Leanmodularforms.seg5_full_intervalIntegrable_I (H : ℝ) (hH : 1 < H) :
    IntervalIntegrable
      (fun t => (fdBoundaryFun H t - I)⁻¹ * deriv (fdBoundaryFun H) t) volume (4/5) 1 :=
  refSeg_intervalIntegrable_aux H (ref_seg5_I H) (by norm_num) (ref_seg5_I_contDiff H)
    (ref_seg5_I_ne_zero H hH) fun _ ht => fdBoundary_sub_I_eventuallyEq_ref_seg5 H ht.1

end
-- Tengoku: root names of this library moved to Tengoku.Leanmodularforms so they do not collide with other libraries (generated)
