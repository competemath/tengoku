import Tengoku.NavierStokesEuler.NavierStokes.OutgoingSchedule
import Tengoku.Seed.Analysis.Normed.Group.Bounded

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Constructed flattening, release, and terminal power tail

This file extends the actual outgoing core.  The angular/pressure-neutral
moment edit is deliberately a separate operation: its required release datum
is used to initialize an explicitly solved scalar ODE, but is not asserted
to be the unedited angular history.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
open NavierStokes.OutgoingSchedule

namespace NavierStokes.OutgoingTail

/-! ## A proved, fixed bound on the actual step derivative -/

/--
@isnad1 id=le.0h1v.s5.7213505ff359 from=translated src=- shape=8b45f9aa vocab=641951be
-/
theorem edge_derivative_nonneg (x : ℝ) :
    0 ≤ 2 * FlatCutoff.edge 1 x / x ^ 3 := by
  by_cases hx : 0 < x
  · exact div_nonneg (mul_nonneg (by norm_num) (FlatCutoff.edge_nonneg 1 x))
      (pow_nonneg hx.le 3)
  · simp [FlatCutoff.edge_of_nonpos 1 (le_of_not_gt hx)]

/--
@isnad1 id=le.0h1v.s5.3347408b5e50 from=translated src=- shape=cfc93f63 vocab=a0a166b8
-/
theorem sigma_derivative_nonneg (x : ℝ) : 0 ≤ deriv sigma x := by
  have ha := FlatPrimitive.edge_hasDerivAt (by norm_num : (0 : ℝ) < 1) x
  have hb : HasDerivAt (fun y : ℝ => FlatCutoff.edge 1 (1 - y))
      (-(2 * FlatCutoff.edge 1 (1 - x) / (1 - x) ^ 3)) x := by
    convert! (FlatPrimitive.edge_hasDerivAt (by norm_num : (0 : ℝ) < 1) (1 - x)).comp x
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)) using 1 ; ring
  have hq := ha.div (ha.fun_add hb) (sigma_denom_pos x).ne'
  change HasDerivAt sigma _ x at hq
  rw [hq.deriv]
  apply div_nonneg
  · nlinarith [mul_nonneg (edge_derivative_nonneg x) (FlatCutoff.edge_nonneg 1 (1 - x)),
      mul_nonneg (FlatCutoff.edge_nonneg 1 x) (edge_derivative_nonneg (1 - x))]
  · positivity

/--
@isnad1 id=eq.1h1v.s5.3062586ce9bb from=translated src=- shape=435a8f96 vocab=85cc0d19
-/
theorem sigma_derivative_zero_left {x : ℝ} (hx : x < 0) : deriv sigma x = 0 := by
  have he : sigma =ᶠ[𝓝 x] (fun _ : ℝ => 0) := by
    filter_upwards [gt_mem_nhds hx] with y hy
    exact sigma_zero hy.le
  rw [he.deriv_eq]
  simp

/--
@isnad1 id=eq.1h1v.s5.adc911dda781 from=translated src=- shape=c5710096 vocab=85cc0d19
-/
theorem sigma_derivative_zero_right {x : ℝ} (hx : 1 < x) : deriv sigma x = 0 := by
  have he : sigma =ᶠ[𝓝 x] (fun _ : ℝ => 1) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact sigma_one hy.le
  rw [he.deriv_eq]
  simp

/--
@isnad1 id=ex.0h0v.s5.fb7a9fa2b3a1 from=translated src=- shape=3a66fa0b vocab=a0a166b8
-/
theorem exists_sigma_derivative_bound :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ x : ℝ, deriv sigma x ≤ S := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    (sigma_contDiff.continuous_deriv (by simp)).continuousOn
  refine ⟨max C 1, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (le_abs_self _).trans ((by simpa using hC x hx : |deriv sigma x| ≤ C).trans
      (le_max_left _ _))
  · have hx' : x < 0 ∨ 1 < x := by simpa only [mem_Icc, not_and_or, not_le] using hx
    rcases hx' with hx' | hx'
    · rw [sigma_derivative_zero_left hx']
      exact (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_right _ _)
    · rw [sigma_derivative_zero_right hx']
      exact (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_right _ _)

def stepBound : ℝ := Classical.choose exists_sigma_derivative_bound

/--
@isnad1 id=le.0h0v.s3.ae33095a673e from=translated src=- shape=ff3a10fc vocab=1e35e9cf
-/
theorem stepBound_ge_one : 1 ≤ stepBound :=
  (Classical.choose_spec exists_sigma_derivative_bound).1

/--
@isnad1 id=le.0h1v.s5.250acc8b1cf5 from=translated src=- shape=9b1bfb77 vocab=d89be344
-/
theorem sigma_derivative_le (x : ℝ) : deriv sigma x ≤ stepBound :=
  (Classical.choose_spec exists_sigma_derivative_bound).2 x

def flattenLength : ℝ := 10 * (stepBound + 1) * Real.log 2 + 1

/--
@isnad1 id=lt.0h0v.s3.6af30c8151c6 from=translated src=- shape=ff3a10fc vocab=fd99e6af
-/
theorem flattenLength_pos : 0 < flattenLength := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold flattenLength
  nlinarith [stepBound_ge_one]

def tailCoefficient : ℝ := Real.exp (-5) / (16 * (stepBound + 1))

/--
@isnad1 id=lt.0h0v.s3.9ed7f7aecac9 from=translated src=- shape=ff3a10fc vocab=f0344b06
-/
theorem tailCoefficient_pos : 0 < tailCoefficient := by
  apply div_pos (Real.exp_pos _)
  nlinarith [stepBound_ge_one]

/--
@isnad1 id=le.0h0v.s5.f7fc57d95cc0 from=translated src=- shape=cb7c774f vocab=e40c7041
-/
theorem tailCoefficient_le : tailCoefficient ≤ Real.exp (-5) / 16 := by
  unfold tailCoefficient
  apply div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num)
  nlinarith [stepBound_ge_one]

/--
@isnad1 id=lt.0h0v.s3.9f47715f93d6 from=translated src=- shape=ffdda526 vocab=f0344b06
-/
theorem tailCoefficient_lt_one : tailCoefficient < 1 := by
  have he : Real.exp (-5 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  linarith [tailCoefficient_le]

structure TailData where
  core : OutgoingSchedule.Parameters
  h : ℝ
  h_pos : 0 < h
  h_small : 2 * h < core.lam

namespace TailData

/--
@isnad1 id=lt.0h1v.s4.10bea0cb2dac from=translated src=- shape=23a617a7 vocab=a9c67bca
-/
theorem h_lt_half (d : TailData) : d.h < 1 / 2 := by
  linarith [d.h_small, d.core.lam_lt]

/--
@isnad1 id=lt.0h1v.s3.1aea0435ce9f from=translated src=- shape=69b989be vocab=1f49e2af
-/
theorem h_lt_lam (d : TailData) : d.h < d.core.lam := by
  linarith [d.h_small, d.h_pos]

/--
@isnad1 id=lt.0h1v.s4.d398a1756ab5 from=translated src=- shape=51aeb660 vocab=3cf0b8a4
-/
theorem one_sub_h_pos (d : TailData) : 0 < 1 - d.h := by
  linarith [d.h_lt_half]

def flattenEnd (d : TailData) : ℝ := d.core.endpoint + flattenLength
def uniformWait (d : TailData) : ℝ := 30 * Real.log (1 / d.core.lam)
def releaseStart (d : TailData) : ℝ := d.flattenEnd + d.uniformWait

/--
@isnad1 id=lt.0h1v.s3.531add53754d from=translated src=- shape=b9369acb vocab=81217add
-/
theorem uniformWait_pos (d : TailData) : 0 < d.uniformWait := by
  unfold uniformWait
  apply mul_pos (by norm_num)
  apply Real.log_pos
  apply (lt_div_iff₀ d.core.lam_pos).mpr
  linarith [d.core.lam_lt]

def longHold (d : TailData) : ℝ := 4 * Real.log (1 / d.h)
def secondRampStart (d : TailData) : ℝ := 1 + d.longHold
def rampEnd (d : TailData) : ℝ := d.secondRampStart + 1

/--
@isnad1 id=lt.0h1v.s3.324d0a983f74 from=translated src=- shape=b9369acb vocab=7cbebbdb
-/
theorem longHold_pos (d : TailData) : 0 < d.longHold := by
  unfold longHold
  apply mul_pos (by norm_num)
  apply Real.log_pos
  apply (lt_div_iff₀ d.h_pos).mpr
  linarith [d.h_lt_half]

/--
@isnad1 id=lt.0h1v.s3.ab9abbc951aa from=translated src=- shape=b9369acb vocab=aa366631
-/
theorem rampEnd_pos (d : TailData) : 0 < d.rampEnd := by
  dsimp [rampEnd, secondRampStart]
  linarith [d.longHold_pos]

def rho (d : TailData) : ℝ := tailCoefficient * d.h

/--
@isnad1 id=lt.0h1v.s3.eaeffc9be21a from=translated src=- shape=b9369acb vocab=b0aacf5d
-/
theorem rho_pos (d : TailData) : 0 < d.rho := mul_pos tailCoefficient_pos d.h_pos

/--
@isnad1 id=lt.0h1v.s4.fbff8a0b3754 from=translated src=- shape=23a617a7 vocab=3c8c6adc
-/
theorem rho_lt_half (d : TailData) : d.rho < 1 / 2 := by
  have hr : d.rho < d.h := by
    unfold rho
    nlinarith [tailCoefficient_lt_one, d.h_pos]
  exact hr.trans d.h_lt_half

end TailData

/-! ## The fixed terminal taper and its positive weighted debt -/

def tailShape (d : TailData) (t : ℝ) : ℝ :=
  1 - d.rho + d.rho * sigma ((t - 1) / 2)

def tailShapeDeriv (d : TailData) (t : ℝ) : ℝ :=
  (d.rho / 2) * deriv sigma ((t - 1) / 2)

/--
@isnad1 id=contdiff.0h1v.s5.fa63e018e726 from=translated src=- shape=1e5679e5 vocab=a47f3c8d
-/
theorem tailShape_contDiff (d : TailData) : ContDiff ℝ ∞ (tailShape d) :=
  contDiff_const.add (contDiff_const.mul
    (sigma_contDiff.comp ((contDiff_id.sub contDiff_const).div_const 2)))

/--
@isnad1 id=contdiff.0h1v.s5.cb39827fc6fc from=translated src=- shape=1e5679e5 vocab=3075724c
-/
theorem tailShapeDeriv_contDiff (d : TailData) : ContDiff ℝ ∞ (tailShapeDeriv d) :=
  contDiff_const.mul (((contDiff_infty_iff_deriv.mp sigma_contDiff).2).comp
    ((contDiff_id.sub contDiff_const).div_const 2))

/--
@isnad1 id=hasderiv.0h2v.s5.186343aca9ea from=translated src=- shape=f4cbe5c8 vocab=cbfba21b
-/
theorem tailShape_hasDerivAt (d : TailData) (t : ℝ) :
    HasDerivAt (tailShape d) (tailShapeDeriv d t) t := by
  have hs := (sigma_contDiff.differentiable (by simp) ((t - 1) / 2)).hasDerivAt
  have hm := (hs.comp t (((hasDerivAt_id t).sub_const 1).div_const 2)).const_mul d.rho
  convert! hm.const_add (1 - d.rho) using 1 ; simp [tailShapeDeriv] ; ring

/--
@isnad1 id=eq.1h2v.s5.7eba45ee476e from=translated src=- shape=372d7548 vocab=9aa79d74
-/
theorem tailShape_early (d : TailData) {t : ℝ} (ht : t ≤ 1) :
    tailShape d t = 1 - d.rho := by
  simp [tailShape, sigma_zero (by linarith : (t - 1) / 2 ≤ 0)]

/--
@isnad1 id=eq.1h2v.s4.ab206f6029c0 from=translated src=- shape=3b8df59d vocab=f452c164
-/
theorem tailShape_late (d : TailData) {t : ℝ} (ht : 3 ≤ t) : tailShape d t = 1 := by
  rw [tailShape, sigma_one (by linarith : 1 ≤ (t - 1) / 2)]
  ring

/--
@isnad1 id=and.0h2v.s5.64c443c6a193 from=translated src=- shape=ff71a8d5 vocab=9aa79d74
-/
theorem tailShape_bounds (d : TailData) (t : ℝ) :
    1 - d.rho ≤ tailShape d t ∧ tailShape d t ≤ 1 := by
  have hlo := mul_nonneg d.rho_pos.le (sigma_nonneg ((t - 1) / 2))
  have hhi := mul_le_mul_of_nonneg_left (sigma_le_one ((t - 1) / 2)) d.rho_pos.le
  unfold tailShape
  constructor <;> linarith

/--
@isnad1 id=lt.0h2v.s4.b382174a62fc from=translated src=- shape=787c1379 vocab=fdfc7472
-/
theorem tailShape_pos (d : TailData) (t : ℝ) : 0 < tailShape d t := by
  linarith [(tailShape_bounds d t).1, d.rho_lt_half]

/--
@isnad1 id=le.0h2v.s4.adec553142cd from=translated src=- shape=787c1379 vocab=948ed544
-/
theorem tailShapeDeriv_nonneg (d : TailData) (t : ℝ) : 0 ≤ tailShapeDeriv d t :=
  mul_nonneg (by exact div_nonneg d.rho_pos.le (by norm_num)) (sigma_derivative_nonneg _)

/--
@isnad1 id=eq.0h1v.s5.47d63218bf16 from=translated src=- shape=9d6bb7ee vocab=1af80d88
-/
theorem tailShapeDeriv_integral (d : TailData) :
    (∫ t in (0 : ℝ)..3, tailShapeDeriv d t) = d.rho := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => tailShape_hasDerivAt d t) ((tailShapeDeriv_contDiff d).continuous.intervalIntegrable 0 3)
  rw [tailShape_late d (by norm_num), tailShape_early d (by norm_num)] at h
  linarith

def tailLogSlope (d : TailData) (t : ℝ) : ℝ := -d.h + tailShapeDeriv d t / tailShape d t

def tailDebt (d : TailData) : ℝ :=
  (∫ t in (0 : ℝ)..3, Real.exp ((1 - d.h) * t) * tailShapeDeriv d t) / (1 - d.rho)

/--
@isnad1 id=and.0h1v.s6.4103fdb707a0 from=translated src=- shape=61053f1e vocab=b82700d8
-/
theorem tailDebt_bounds (d : TailData) :
    d.rho / (1 - d.rho) ≤ tailDebt d ∧
      tailDebt d ≤ Real.exp 3 * d.rho / (1 - d.rho) := by
  have hden : 0 < 1 - d.rho := by linarith [d.rho_lt_half]
  have hc : Continuous (fun t => Real.exp ((1 - d.h) * t) * tailShapeDeriv d t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (tailShapeDeriv_contDiff d).continuous
  have hlo := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 3)
    (by norm_num) ((tailShapeDeriv_contDiff d).continuous.intervalIntegrable 0 3)
    (hc.intervalIntegrable 0 3) (fun t ht => ?_)
  have hhi := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 3)
    (g := fun t => Real.exp 3 * tailShapeDeriv d t)
    (by norm_num) (hc.intervalIntegrable 0 3)
    ((continuous_const.mul (tailShapeDeriv_contDiff d).continuous).intervalIntegrable 0 3)
    (fun t ht => ?_)
  · rw [tailShapeDeriv_integral] at hlo
    rw [intervalIntegral.integral_const_mul, tailShapeDeriv_integral] at hhi
    exact ⟨(div_le_div_iff_of_pos_right hden).mpr hlo,
      (div_le_div_iff_of_pos_right hden).mpr hhi⟩
  · have he : Real.exp ((1 - d.h) * t) ≤ Real.exp 3 := by
      apply Real.exp_le_exp.mpr
      nlinarith [d.h_pos, ht.1, ht.2]
    exact mul_le_mul_of_nonneg_right he (tailShapeDeriv_nonneg d t)
  · have he : 1 ≤ Real.exp ((1 - d.h) * t) :=
      Real.one_le_exp_iff.mpr (mul_nonneg d.one_sub_h_pos.le ht.1)
    nlinarith [mul_le_mul_of_nonneg_right he (tailShapeDeriv_nonneg d t)]

/--
@isnad1 id=lt.0h1v.s3.797fc7526ce5 from=translated src=- shape=b9369acb vocab=46bf8f75
-/
theorem tailDebt_pos (d : TailData) : 0 < tailDebt d :=
  (div_pos d.rho_pos (by linarith [d.rho_lt_half])).trans_le (tailDebt_bounds d).1

/--
@isnad1 id=lt.0h1v.s4.a40f2ea41e1c from=translated src=- shape=5ac1586c vocab=b338d710
-/
theorem tailDebt_small (d : TailData) : tailDebt d < Real.exp (-2) * d.h := by
  have hden : 0 < 1 - d.rho := by linarith [d.rho_lt_half]
  have hp : 0 ≤ Real.exp 3 * d.rho := mul_nonneg (Real.exp_pos _).le d.rho_pos.le
  have hdiv : Real.exp 3 * d.rho / (1 - d.rho) ≤ 2 * Real.exp 3 * d.rho := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_nonneg hp (show 0 ≤ 1 - 2 * d.rho by linarith [d.rho_lt_half])]
  have hr : d.rho ≤ (Real.exp (-5) / 16) * d.h :=
    mul_le_mul_of_nonneg_right tailCoefficient_le d.h_pos.le
  have hb : tailDebt d ≤ Real.exp (-2) * d.h / 8 := by
    calc
      tailDebt d ≤ Real.exp 3 * d.rho / (1 - d.rho) := (tailDebt_bounds d).2
      _ ≤ 2 * Real.exp 3 * d.rho := hdiv
      _ ≤ 2 * Real.exp 3 * ((Real.exp (-5) / 16) * d.h) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = (Real.exp 3 * Real.exp (-5)) * d.h / 8 := by ring
      _ = Real.exp (-2) * d.h / 8 := by rw [← Real.exp_add]; norm_num
  exact hb.trans_lt (by nlinarith [mul_pos (Real.exp_pos (-2)) d.h_pos])

/--
@isnad1 id=and.0h2v.s6.364b67817c15 from=translated src=- shape=f70f79f4 vocab=4c172e14
-/
theorem tail_taper_log_derivative (d : TailData) (t : ℝ) :
    0 ≤ tailShapeDeriv d t / tailShape d t ∧
      tailShapeDeriv d t / tailShape d t < d.h / 4 := by
  have hS : 0 ≤ stepBound := le_trans (by norm_num) stepBound_ge_one
  have hcoef : tailCoefficient * stepBound ≤ 1 / 16 := by
    unfold tailCoefficient
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < 16 * (stepBound + 1) by nlinarith)).mpr
    have he : Real.exp (-5 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right he hS]
  have hder : tailShapeDeriv d t ≤ d.rho / 2 * stepBound :=
    mul_le_mul_of_nonneg_left (sigma_derivative_le _) (by exact div_nonneg d.rho_pos.le (by norm_num))
  have hrS : d.rho * stepBound ≤ d.h / 16 := by
    have h := mul_le_mul_of_nonneg_right hcoef d.h_pos.le
    unfold TailData.rho
    nlinarith
  have hhalf : 1 / 2 ≤ tailShape d t := by
    linarith [(tailShape_bounds d t).1, d.rho_lt_half]
  have hratio : tailShapeDeriv d t / tailShape d t ≤ d.rho * stepBound := by
    apply (div_le_iff₀ (tailShape_pos d t)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hhalf (mul_nonneg d.rho_pos.le hS)]
  exact ⟨div_nonneg (tailShapeDeriv_nonneg d t) (tailShape_pos d t).le,
    hratio.trans_lt (by linarith [d.h_pos])⟩

/-! ## Actual release coefficient and the integrating-factor solution -/

def releaseSlope (d : TailData) (t : ℝ) : ℝ :=
  -d.core.lam - (1 - d.core.lam) * sigma t +
    (1 - d.h) * sigma (t - d.secondRampStart)

/--
@isnad1 id=contdiff.0h1v.s5.5124fb62d9d5 from=translated src=- shape=1e5679e5 vocab=727ab5b7
-/
theorem releaseSlope_contDiff (d : TailData) : ContDiff ℝ ∞ (releaseSlope d) :=
  (contDiff_const.sub (contDiff_const.mul sigma_contDiff)).add
    (contDiff_const.mul (sigma_contDiff.comp (contDiff_id.sub contDiff_const)))

/--
@isnad1 id=eq.1h2v.s4.81f93537d4e0 from=translated src=- shape=d506f49f vocab=a344c253
-/
theorem releaseSlope_early (d : TailData) {t : ℝ} (ht : t ≤ 0) :
    releaseSlope d t = -d.core.lam := by
  have ht' : t - d.secondRampStart ≤ 0 := by
    dsimp [TailData.secondRampStart]
    linarith [d.longHold_pos]
  simp [releaseSlope, sigma_zero ht, sigma_zero ht']

/--
@isnad1 id=eq.2h2v.s5.53d392ec7369 from=translated src=- shape=f97244da vocab=119158db
-/
theorem releaseSlope_plateau (d : TailData) {t : ℝ} (ht : 1 ≤ t)
    (ht' : t ≤ d.secondRampStart) : releaseSlope d t = -1 := by
  rw [releaseSlope, sigma_one ht, sigma_zero (by linarith : t - d.secondRampStart ≤ 0)]
  ring

/--
@isnad1 id=eq.1h2v.s4.5f2b6ac17ff7 from=translated src=- shape=55127b9d vocab=fb4d9914
-/
theorem releaseSlope_late (d : TailData) {t : ℝ} (ht : d.rampEnd ≤ t) :
    releaseSlope d t = -d.h := by
  have h1 : 1 ≤ t := by
    dsimp [TailData.rampEnd, TailData.secondRampStart] at ht
    linarith [d.longHold_pos]
  have h2 : 1 ≤ t - d.secondRampStart := by dsimp [TailData.rampEnd] at ht; linarith
  rw [releaseSlope, sigma_one h1, sigma_one h2]
  ring

/--
@isnad1 id=and.0h2v.s4.2134ad68a3bf from=translated src=- shape=28d1915b vocab=bbaea8b5
-/
theorem releaseSlope_bounds (d : TailData) (t : ℝ) :
    -1 ≤ releaseSlope d t ∧ releaseSlope d t ≤ -d.h := by
  have ha0 := sigma_nonneg t
  have ha1 := sigma_le_one t
  have hb0 := sigma_nonneg (t - d.secondRampStart)
  have hab : sigma (t - d.secondRampStart) ≤ sigma t := by
    apply sigma_monotone
    dsimp [TailData.secondRampStart]
    linarith [d.longHold_pos]
  have hl : 0 ≤ 1 - d.core.lam := by linarith [d.core.lam_lt]
  have hh : 0 ≤ 1 - d.h := d.one_sub_h_pos.le
  have hla := mul_le_mul_of_nonneg_left ha1 hl
  have hhb := mul_nonneg hh hb0
  have hba := mul_le_mul_of_nonneg_left hab hh
  have hgap := mul_le_mul_of_nonneg_left ha1 (sub_nonneg.mpr d.h_lt_lam.le)
  unfold releaseSlope
  constructor <;> nlinarith

def releaseRate (d : TailData) (t : ℝ) : ℝ := 1 + releaseSlope d t
def releaseSource (d : TailData) (t : ℝ) : ℝ := -releaseSlope d t - d.h
def initialLag (d : TailData) : ℝ := (d.core.lam - d.h) / (1 - d.core.lam)

/--
@isnad1 id=lt.0h1v.s3.08ed80971c19 from=translated src=- shape=b70c6bb1 vocab=dd956868
-/
theorem initialLag_gt_h (d : TailData) : d.h < initialLag d := by
  apply (lt_div_iff₀ (show 0 < 1 - d.core.lam by linarith [d.core.lam_lt])).mpr
  nlinarith [d.h_small, mul_pos d.h_pos d.core.lam_pos]

/--
@isnad1 id=contdiff.0h1v.s5.ff25de468194 from=translated src=- shape=1e5679e5 vocab=19a8fde7
-/
theorem releaseRate_contDiff (d : TailData) : ContDiff ℝ ∞ (releaseRate d) :=
  contDiff_const.add (releaseSlope_contDiff d)

/--
@isnad1 id=contdiff.0h1v.s5.e66d42dddec5 from=translated src=- shape=1e5679e5 vocab=20391be4
-/
theorem releaseSource_contDiff (d : TailData) : ContDiff ℝ ∞ (releaseSource d) :=
  (releaseSlope_contDiff d).neg.sub contDiff_const

def linearLag (a b : ℝ → ℝ) (q : ℝ) (t : ℝ) : ℝ :=
  Real.exp (-primitive a t) *
    (q + primitive (fun v => Real.exp (primitive a v) * b v) t)

/--
@isnad1 id=contdiff.2h3v.s6.70bd67e0aba7 from=translated src=- shape=8a820acf vocab=2a82c28f
-/
theorem linearLag_contDiff {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (q : ℝ) : ContDiff ℝ ∞ (linearLag a b q) :=
  (primitive_contDiff ha).neg.exp.mul
    (contDiff_const.add (primitive_contDiff ((primitive_contDiff ha).exp.mul hb)))

/--
@isnad1 id=eq.0h3v.s4.9ee19c1628ec from=translated src=- shape=52ac882e vocab=b32bd5a5
-/
theorem linearLag_initial (a b : ℝ → ℝ) (q : ℝ) : linearLag a b q 0 = q := by
  simp [linearLag, primitive]

/--
@isnad1 id=hasderiv.2h4v.s6.a237b995c749 from=translated src=- shape=9a8a4bd1 vocab=092f6756
-/
theorem linearLag_hasDerivAt {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (q t : ℝ) : HasDerivAt (linearLag a b q) (b t - a t * linearLag a b q t) t := by
  have hc : Continuous (fun v => Real.exp (primitive a v) * b v) :=
    (Real.continuous_exp.comp (continuous_iff_continuousAt.mpr
      (fun v => (primitive_hasDerivAt ha v).continuousAt))).mul hb
  have h := ((primitive_hasDerivAt ha t).neg.exp).mul
    ((primitive_hasDerivAt hc t).const_add q)
  have he : Real.exp (-primitive a t) * Real.exp (primitive a t) = 1 := by
    rw [← Real.exp_add]
    simp
  convert! h using 1
  dsimp [linearLag]
  nlinarith [congrArg (fun v : ℝ => v * b t) he]

def releaseLag (d : TailData) : ℝ → ℝ :=
  linearLag (releaseRate d) (releaseSource d) (initialLag d)

/--
@isnad1 id=contdiff.0h1v.s5.ae5cfd547554 from=translated src=- shape=1e5679e5 vocab=3d881bbc
-/
theorem releaseLag_contDiff (d : TailData) : ContDiff ℝ ∞ (releaseLag d) :=
  linearLag_contDiff (releaseRate_contDiff d) (releaseSource_contDiff d) _

/--
@isnad1 id=eq.0h1v.s3.383d28e08041 from=translated src=- shape=f017b39a vocab=bd950333
-/
theorem releaseLag_initial (d : TailData) : releaseLag d 0 = initialLag d :=
  linearLag_initial _ _ _

/--
@isnad1 id=eq.0h2v.s6.2345c52dab1e from=translated src=- shape=061735ab vocab=8dc55571
-/
theorem releaseLag_equation (d : TailData) (t : ℝ) :
    deriv (releaseLag d) t + (1 + releaseSlope d t) * releaseLag d t =
      -releaseSlope d t - d.h := by
  unfold releaseLag
  rw [(linearLag_hasDerivAt (releaseRate_contDiff d).continuous
    (releaseSource_contDiff d).continuous (initialLag d) t).deriv]
  unfold releaseRate releaseSource
  ring

/--
@isnad1 id=le.0h2v.s4.f90753c0f9fa from=translated src=- shape=787c1379 vocab=869cd1a5
-/
theorem release_source_nonneg (d : TailData) (t : ℝ) : 0 ≤ releaseSource d t := by
  dsimp [releaseSource]
  linarith [(releaseSlope_bounds d t).2]

/--
@isnad1 id=and.0h2v.s4.3fbb40709792 from=translated src=- shape=558943df vocab=ac477bed
-/
theorem release_rate_bounds (d : TailData) (t : ℝ) :
    0 ≤ releaseRate d t ∧ releaseRate d t ≤ 1 := by
  dsimp [releaseRate]
  constructor <;> linarith [(releaseSlope_bounds d t).1, (releaseSlope_bounds d t).2, d.h_pos]

/--
@isnad1 id=le.0h1v.s4.bb0219c2b1f5 from=translated src=- shape=7aab2fa7 vocab=2dc5b0a4
-/
theorem release_rate_integral_bound (d : TailData) :
    primitive (releaseRate d) d.rampEnd ≤ 2 := by
  have hc := (releaseRate_contDiff d).continuous
  have h1 : (∫ t in (0 : ℝ)..1, releaseRate d t) ≤ 1 := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1)
      (g := fun _ => (1 : ℝ)) (by norm_num) (hc.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1) (fun t _ => (release_rate_bounds d t).2)
    simpa using h
  have hm : (∫ t in (1 : ℝ)..d.secondRampStart, releaseRate d t) = 0 := by
    calc
      _ = ∫ _t in (1 : ℝ)..d.secondRampStart, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' := uIcc_of_le (show 1 ≤ d.secondRampStart by
          dsimp [TailData.secondRampStart]; linarith [d.longHold_pos]) ▸ ht
        dsimp [releaseRate]
        rw [releaseSlope_plateau d ht'.1 ht'.2]
        norm_num
      _ = 0 := by simp
  have h2 : (∫ t in d.secondRampStart..d.rampEnd, releaseRate d t) ≤ 1 := by
    have hle : d.secondRampStart ≤ d.rampEnd := by dsimp [TailData.rampEnd]; linarith
    have h := intervalIntegral.integral_mono_on (μ := volume) hle
      (g := fun _ => (1 : ℝ)) (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun t _ => (release_rate_bounds d t).2)
    simpa [TailData.rampEnd] using h
  have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 d.secondRampStart)
  have hb := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 d.secondRampStart) (hc.intervalIntegrable d.secondRampStart d.rampEnd)
  unfold primitive
  linarith

/--
@isnad1 id=le.0h1v.s4.93896f9426d3 from=translated src=- shape=f0879e89 vocab=995a306d
-/
theorem releaseLag_lower (d : TailData) :
    Real.exp (-2) * initialLag d ≤ releaseLag d d.rampEnd := by
  have hsource : 0 ≤ primitive
      (fun t => Real.exp (primitive (releaseRate d) t) * releaseSource d t) d.rampEnd :=
    intervalIntegral.integral_nonneg d.rampEnd_pos.le
      (fun t _ => mul_nonneg (Real.exp_pos _).le (release_source_nonneg d t))
  have he : Real.exp (-2) ≤ Real.exp (-primitive (releaseRate d) d.rampEnd) :=
    Real.exp_le_exp.mpr (by linarith [release_rate_integral_bound d])
  have hq : 0 ≤ initialLag d := d.h_pos.le.trans (initialLag_gt_h d).le
  unfold releaseLag linearLag
  nlinarith [mul_nonneg (Real.exp_pos (-primitive (releaseRate d) d.rampEnd)).le hsource,
    mul_le_mul_of_nonneg_right he hq]

/--
@isnad1 id=lt.0h1v.s3.81b394da6e9b from=translated src=- shape=515bdd1c vocab=96509275
-/
theorem releaseLag_gt_tailDebt (d : TailData) : tailDebt d < releaseLag d d.rampEnd := by
  have h := mul_lt_mul_of_pos_left (initialLag_gt_h d) (Real.exp_pos (-2))
  exact (tailDebt_small d).trans (h.trans_le (releaseLag_lower d))

def decayHold (d : TailData) : ℝ :=
  Real.log (releaseLag d d.rampEnd / tailDebt d) / (1 - d.h)

/--
@isnad1 id=lt.0h1v.s3.71a255332ac4 from=translated src=- shape=b9369acb vocab=734f52ce
-/
theorem decayHold_pos (d : TailData) : 0 < decayHold d := by
  apply div_pos _ d.one_sub_h_pos
  apply Real.log_pos
  exact (one_lt_div (tailDebt_pos d)).mpr (releaseLag_gt_tailDebt d)

/--
@isnad1 id=eq.0h1v.s5.14e94aeeff15 from=translated src=- shape=68291c5d vocab=7c7ab3eb
-/
theorem decayHold_hits_target (d : TailData) :
    releaseLag d d.rampEnd * Real.exp (-(1 - d.h) * decayHold d) = tailDebt d := by
  have hq : 0 < releaseLag d d.rampEnd := (tailDebt_pos d).trans (releaseLag_gt_tailDebt d)
  have hd := tailDebt_pos d
  have he : -(1 - d.h) * decayHold d = -Real.log (releaseLag d d.rampEnd / tailDebt d) := by
    unfold decayHold
    field_simp [d.one_sub_h_pos.ne']
  rw [he, Real.exp_neg, Real.exp_log (div_pos hq hd)]
  field_simp

/-! ## One globally smooth positive angular profile -/

def logShape (eta : ℝ) : ℝ := Real.log (1 + eta ^ 2)

/--
@isnad1 id=contdiff.0h0v.s5.9cde73d45288 from=translated src=- shape=3cea26be vocab=53bed621
-/
theorem logShape_contDiff : ContDiff ℝ ∞ logShape :=
  (contDiff_const.add (contDiff_id.pow 2)).log (fun eta => by positivity)

def flattenFactor (d : TailData) (p : ℝ × ℝ) : ℝ :=
  Real.exp (sigma ((p.1 - d.core.endpoint) / flattenLength) * (logShape p.2 - Real.log 2))

def flattened (d : TailData) (p : ℝ × ℝ) : ℝ :=
  angular d.core.P d.core.dropLength d.core.lam p * flattenFactor d p

/--
@isnad1 id=contdiff.0h1v.s6.ee4dccd93476 from=translated src=- shape=6114a22d vocab=5168c61f
-/
theorem flattenFactor_contDiff (d : TailData) : ContDiff ℝ ∞ (flattenFactor d) :=
  ((sigma_contDiff.comp ((contDiff_fst.sub contDiff_const).div_const flattenLength)).mul
    ((logShape_contDiff.comp contDiff_snd).sub contDiff_const)).exp

/--
@isnad1 id=lt.0h2v.s4.d2d9cce30ff6 from=translated src=- shape=76f19d4b vocab=9925d612
-/
theorem flattened_pos (d : TailData) (p : ℝ × ℝ) : 0 < flattened d p :=
  mul_pos (angular_pos d.core.P_pos _ _ _) (Real.exp_pos _)

/--
@isnad1 id=eq.1h3v.s4.bff321e77a50 from=translated src=- shape=cbd96820 vocab=5cbea10c
-/
theorem flattenFactor_before (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : y ≤ d.core.endpoint) : flattenFactor d (y, eta) = 1 := by
  have hs : (y - d.core.endpoint) / flattenLength ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) flattenLength_pos.le
  simp [flattenFactor, sigma_zero hs]

/--
@isnad1 id=eq.1h3v.s5.a4f92fca0f83 from=translated src=- shape=4fa9ad91 vocab=c06400eb
-/
theorem flattened_before (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : y ≤ d.core.endpoint) :
    flattened d (y, eta) = angular d.core.P d.core.dropLength d.core.lam (y, eta) := by
  simp [flattened, flattenFactor_before d eta hy]

/--
@isnad1 id=eq.1h3v.s5.414f68331c57 from=translated src=- shape=a217aeff vocab=0a356716
-/
theorem flattened_uniform (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : d.flattenEnd ≤ y) :
    flattened d (y, eta) = radialAmplitude d.core.P d.core.dropLength d.core.lam y / 2 := by
  have hs : 1 ≤ (y - d.core.endpoint) / flattenLength := by
    apply (le_div_iff₀ flattenLength_pos).mpr
    dsimp [TailData.flattenEnd] at hy
    linarith
  have hp : 0 < 1 + eta ^ 2 := by positivity
  simp only [flattened, angular, flattenFactor, sigma_one hs, one_mul, logShape,
    Real.exp_sub, Real.exp_log hp, Real.exp_log (by norm_num : (0 : ℝ) < 2), shape]
  field_simp

def releaseAdjustment (d : TailData) : ℝ → ℝ :=
  primitive (fun t => releaseSlope d t + d.core.lam)

/--
@isnad1 id=contdiff.0h1v.s5.8caf4f67c7c2 from=translated src=- shape=1e5679e5 vocab=4f0679ea
-/
theorem releaseAdjustment_contDiff (d : TailData) : ContDiff ℝ ∞ (releaseAdjustment d) :=
  primitive_contDiff ((releaseSlope_contDiff d).add contDiff_const)

/--
@isnad1 id=eq.1h2v.s4.086cf9f3209b from=translated src=- shape=a7faa7d3 vocab=499604cd
-/
theorem releaseAdjustment_early (d : TailData) {t : ℝ} (ht : t ≤ 0) :
    releaseAdjustment d t = 0 := by
  unfold releaseAdjustment primitive
  calc
    _ = ∫ _v in (0 : ℝ)..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro v hv
      dsimp only
      rw [releaseSlope_early d ((uIcc_of_ge ht ▸ hv).2)]
      ring
    _ = 0 := by simp

/--
@isnad1 id=eq.2h3v.s5.e12ec8f6e98a from=translated src=- shape=d40d7183 vocab=4fb1d099
-/
theorem releaseAdjustment_late (d : TailData) {a t : ℝ}
    (ha : d.rampEnd ≤ a) (hat : a ≤ t) :
    releaseAdjustment d t = releaseAdjustment d a + (d.core.lam - d.h) * (t - a) := by
  have h := primitive_increment (g := fun v => releaseSlope d v + d.core.lam)
    ((releaseSlope_contDiff d).continuous.add continuous_const) a t (d.core.lam - d.h) ?_
  · simpa only [releaseAdjustment, mul_comm (t - a)] using h
  · intro v hv
    rw [releaseSlope_late d (ha.trans (uIcc_of_le hat ▸ hv).1)]
    ring

def tailStart (d : TailData) : ℝ := d.releaseStart + d.rampEnd + decayHold d
def tailEnd (d : TailData) : ℝ := tailStart d + 3

/--
@isnad1 id=lt.0h1v.s3.26d831c1d7bc from=translated src=- shape=b70c6bb1 vocab=3ddecf63
-/
theorem releaseStart_gt_flattenEnd (d : TailData) : d.flattenEnd < d.releaseStart := by
  dsimp [TailData.releaseStart]
  linarith [d.uniformWait_pos]

/--
@isnad1 id=lt.0h1v.s3.efc4888ac53f from=translated src=- shape=7718e021 vocab=eac6fe72
-/
theorem flattenEnd_gt_core (d : TailData) : d.core.endpoint < d.flattenEnd := by
  dsimp [TailData.flattenEnd]
  linarith [flattenLength_pos]

/--
@isnad1 id=lt.0h1v.s3.bcf3e5bfaa40 from=translated src=- shape=b70c6bb1 vocab=72e7b37a
-/
theorem tailStart_gt_release (d : TailData) : d.releaseStart < tailStart d := by
  dsimp [tailStart]
  linarith [d.rampEnd_pos, decayHold_pos d]

def finalAngular (d : TailData) (p : ℝ × ℝ) : ℝ :=
  flattened d p * Real.exp (releaseAdjustment d (p.1 - d.releaseStart)) *
    (tailShape d (p.1 - tailStart d) / (1 - d.rho))

/--
@isnad1 id=lt.0h2v.s4.afc06add62c5 from=translated src=- shape=76f19d4b vocab=242de4c6
-/
theorem finalAngular_pos (d : TailData) (p : ℝ × ℝ) : 0 < finalAngular d p :=
  mul_pos (mul_pos (flattened_pos d p) (Real.exp_pos _))
    (div_pos (tailShape_pos d _) (by linarith [d.rho_lt_half]))

/--
@isnad1 id=eq.1h3v.s5.1d7b17713253 from=translated src=- shape=4fa9ad91 vocab=15dd7024
-/
theorem finalAngular_before (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : y ≤ d.core.endpoint) :
    finalAngular d (y, eta) = angular d.core.P d.core.dropLength d.core.lam (y, eta) := by
  have hrel : y - d.releaseStart ≤ 0 := by
    linarith [flattenEnd_gt_core d, releaseStart_gt_flattenEnd d]
  have htail : y - tailStart d ≤ 1 := by linarith [tailStart_gt_release d]
  have hden : 1 - d.rho ≠ 0 := by linarith [d.rho_lt_half]
  simp [finalAngular, flattened_before d eta hy, releaseAdjustment_early d hrel,
    tailShape_early d htail, hden]

def carrier (d : TailData) (y : ℝ) : ℝ :=
  (radialAmplitude d.core.P d.core.dropLength d.core.lam y / 2) *
    Real.exp (releaseAdjustment d (y - d.releaseStart))

/--
@isnad1 id=lt.0h2v.s4.effe9a0de378 from=translated src=- shape=787c1379 vocab=a61a4202
-/
theorem carrier_pos (d : TailData) (y : ℝ) : 0 < carrier d y := by
  unfold carrier radialAmplitude
  exact mul_pos (div_pos (mul_pos d.core.P_pos (Real.exp_pos _)) (by norm_num)) (Real.exp_pos _)

/--
@isnad1 id=eq.1h3v.s6.4eac49807fe2 from=translated src=- shape=3b0f7220 vocab=566d64b8
-/
theorem finalAngular_uniform (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : d.flattenEnd ≤ y) :
    finalAngular d (y, eta) = carrier d y * (tailShape d (y - tailStart d) / (1 - d.rho)) := by
  rw [finalAngular, flattened_uniform d eta hy]
  rfl

/--
@isnad1 id=eq.1h4v.s4.2af2ca9ae30e from=translated src=- shape=fca01ce1 vocab=b6c36682
-/
theorem finalAngular_eta_independent (d : TailData) (eta eta' : ℝ) {y : ℝ}
    (hy : d.flattenEnd ≤ y) : finalAngular d (y, eta) = finalAngular d (y, eta') := by
  rw [finalAngular_uniform d eta hy, finalAngular_uniform d eta' hy]

/--
@isnad1 id=eq.2h3v.s5.b5de5b1a7fa3 from=translated src=- shape=08ed62de vocab=7adaf124
-/
theorem finalAngular_uniform_wait (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : d.flattenEnd ≤ y) (hy' : y ≤ d.releaseStart) :
    finalAngular d (y, eta) = radialAmplitude d.core.P d.core.dropLength d.core.lam y / 2 := by
  have htail : y - tailStart d ≤ 1 := by linarith [tailStart_gt_release d]
  have hden : 1 - d.rho ≠ 0 := by linarith [d.rho_lt_half]
  rw [finalAngular_uniform d eta hy]
  simp [carrier, releaseAdjustment_early d (by linarith : y - d.releaseStart ≤ 0),
    tailShape_early d htail, hden]

/--
@isnad1 id=le.0h1v.s3.f8f8da6d796d from=translated src=- shape=c14c2a45 vocab=6eb5e634
-/
theorem coreEndpoint_ge_hold (d : TailData) : d.core.holdStart ≤ d.core.endpoint := by
  have h := d.core.pulseStart_ge_hold
  dsimp [OutgoingSchedule.Parameters.endpoint]
  linarith [d.core.pulseLength_pos]

/--
@isnad1 id=eq.2h3v.s6.248e5f7e50f1 from=translated src=- shape=ff9a3dc6 vocab=0116fbda
-/
theorem carrier_late_scaling (d : TailData) {a y : ℝ}
    (ha : d.releaseStart + d.rampEnd ≤ a) (hay : a ≤ y) :
    carrier d y = carrier d a * Real.exp (-(1 / 2 + d.h) * (y - a)) := by
  have har : d.rampEnd ≤ a - d.releaseStart := by linarith
  have hat : a - d.releaseStart ≤ y - d.releaseStart := by linarith
  have hahold : d.core.holdStart ≤ a := by
    linarith [coreEndpoint_ge_hold d, flattenEnd_gt_core d, releaseStart_gt_flattenEnd d,
      d.rampEnd_pos]
  have hE := radialAmplitude_hold d.core.dropLength_pos.le hahold hay
    (P := d.core.P) (lam := d.core.lam)
  have hG := releaseAdjustment_late d har hat
  unfold carrier
  rw [hE, hG, Real.exp_add]
  have he : Real.exp (-(1 / 2 + d.core.lam) * (y - a)) *
      Real.exp ((d.core.lam - d.h) * ((y - d.releaseStart) - (a - d.releaseStart))) =
      Real.exp (-(1 / 2 + d.h) * (y - a)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = ((radialAmplitude d.core.P d.core.dropLength d.core.lam a / 2) *
        Real.exp (releaseAdjustment d (a - d.releaseStart))) *
      (Real.exp (-(1 / 2 + d.core.lam) * (y - a)) *
        Real.exp ((d.core.lam - d.h) * ((y - d.releaseStart) - (a - d.releaseStart)))) := by ring
    _ = _ := by rw [he]

def powerConstant (d : TailData) : ℝ :=
  carrier d (tailStart d) * Real.exp ((1 / 2 + d.h) * tailStart d) / (1 - d.rho)

/--
@isnad1 id=lt.0h1v.s3.a42cdd92213c from=translated src=- shape=b9369acb vocab=92cc47c6
-/
theorem powerConstant_pos (d : TailData) : 0 < powerConstant d :=
  div_pos (mul_pos (carrier_pos d _) (Real.exp_pos _)) (by linarith [d.rho_lt_half])

/--
@isnad1 id=eq.1h3v.s6.75028fddd15e from=translated src=- shape=812b1017 vocab=f9b69582
-/
theorem finalAngular_tail (d : TailData) (eta : ℝ) {y : ℝ} (hy : tailStart d ≤ y) :
    finalAngular d (y, eta) =
      powerConstant d * Real.exp (-(1 / 2 + d.h) * y) * tailShape d (y - tailStart d) := by
  have hflat : d.flattenEnd ≤ y := by
    linarith [tailStart_gt_release d, releaseStart_gt_flattenEnd d]
  have hstart : d.releaseStart + d.rampEnd ≤ tailStart d := by
    dsimp [tailStart]
    linarith [decayHold_pos d]
  rw [finalAngular_uniform d eta hflat, carrier_late_scaling d hstart hy]
  have he : Real.exp (-(1 / 2 + d.h) * (y - tailStart d)) =
      Real.exp ((1 / 2 + d.h) * tailStart d) * Real.exp (-(1 / 2 + d.h) * y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  unfold powerConstant
  ring

/--
@isnad1 id=eq.1h3v.s6.3ca42ea70fdf from=translated src=- shape=b48d78c3 vocab=a98c3e01
-/
theorem finalAngular_eventual_power (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : tailEnd d ≤ y) :
    finalAngular d (y, eta) = powerConstant d * Real.exp (-(1 / 2 + d.h) * y) := by
  have hy' : tailStart d ≤ y := by dsimp [tailEnd] at hy; linarith
  have ht : 3 ≤ y - tailStart d := by dsimp [tailEnd] at hy; linarith
  rw [finalAngular_tail d eta hy', tailShape_late d ht, mul_one]

/--
@isnad1 id=eq.2h3v.s6.60f73670e629 from=translated src=- shape=9ac955c4 vocab=e6c6b77a
-/
theorem finalAngular_radial_power (d : TailData) (eta : ℝ) {X : ℝ}
    (hX : 0 < X) (hfar : tailEnd d ≤ Real.log X) :
    finalAngular d (Real.log X, eta) = powerConstant d * X ^ (-(1 / 2 + d.h)) := by
  rw [finalAngular_eventual_power d eta hfar, Real.rpow_def_of_pos hX]
  congr 2
  ring

/--
@isnad1 id=eq.0h4v.s6.0a5e590fc0ed from=translated src=- shape=e49b2c1b vocab=05cbd429
-/
theorem axial_product_unchanged (d : TailData) (amp : ℝ → ℝ) (eta y : ℝ) :
    finalAngular d (y, eta) * axial d.core amp (y, eta) =
      angular d.core.P d.core.dropLength d.core.lam (y, eta) * axial d.core amp (y, eta) := by
  by_cases hy : y ≤ d.core.endpoint
  · rw [finalAngular_before d eta hy]
  · rw [axial_after_pulse d.core amp eta (le_of_not_ge hy)]
    simp

/-! ## The prescribed taper is an actual backward lag solution -/

def tailRate (d : TailData) (t : ℝ) : ℝ := 1 + tailLogSlope d t

/--
@isnad1 id=contdiff.0h1v.s5.b1b2604e7ecb from=translated src=- shape=1e5679e5 vocab=7324e20f
-/
theorem tailRate_contDiff (d : TailData) : ContDiff ℝ ∞ (tailRate d) :=
  contDiff_const.add (contDiff_const.add
    ((tailShapeDeriv_contDiff d).div (tailShape_contDiff d) (fun t => (tailShape_pos d t).ne')))

def weightedTailDerivative (d : TailData) (t : ℝ) : ℝ :=
  Real.exp ((1 - d.h) * t) * tailShapeDeriv d t

/--
@isnad1 id=contdiff.0h1v.s5.87daa423eae7 from=translated src=- shape=1e5679e5 vocab=c65e824a
-/
theorem weightedTailDerivative_contDiff (d : TailData) :
    ContDiff ℝ ∞ (weightedTailDerivative d) :=
  (contDiff_const.mul contDiff_id).exp.mul (tailShapeDeriv_contDiff d)

/--
@isnad1 id=eq.0h2v.s6.c62b8b35c93f from=translated src=- shape=db7aad96 vocab=12244304
-/
theorem tailRate_primitive (d : TailData) (t : ℝ) :
    primitive (tailRate d) t =
      (1 - d.h) * t + Real.log (tailShape d t) - Real.log (1 - d.rho) := by
  have hd : ∀ v : ℝ, HasDerivAt
      (fun x : ℝ => (1 - d.h) * x + Real.log (tailShape d x)) (tailRate d v) v := by
    intro v
    convert! ((hasDerivAt_id v).const_mul (1 - d.h)).add
      ((tailShape_hasDerivAt d v).log (tailShape_pos d v).ne') using 1
    unfold tailRate tailLogSlope
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    ((tailRate_contDiff d).continuous.intervalIntegrable 0 t)
  simpa [primitive, tailShape_early d (show (0 : ℝ) ≤ 1 by norm_num)] using hi

/--
@isnad1 id=eq.0h2v.s6.a95ec7878894 from=translated src=- shape=ec2d3fe7 vocab=33612a09
-/
theorem tail_integrating_factor (d : TailData) (t : ℝ) :
    Real.exp (primitive (tailRate d) t) =
      Real.exp ((1 - d.h) * t) * tailShape d t / (1 - d.rho) := by
  rw [tailRate_primitive, Real.exp_sub, Real.exp_add,
    Real.exp_log (tailShape_pos d t),
    Real.exp_log (show 0 < 1 - d.rho by linarith [d.rho_lt_half])]

/-- This is exactly the weighted integral prescribed for `Qp` in stage 5.
@isnad1 id=eq.0h1v.s6.a0cea7f92f84 from=translated src=- shape=db34822f vocab=3d3a73e9
-/
theorem tailDebt_source_formula (d : TailData) :
    tailDebt d = ∫ v in (0 : ℝ)..3,
      Real.exp (primitive (tailRate d) v) * (tailShapeDeriv d v / tailShape d v) := by
  unfold tailDebt
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro v _
  dsimp only
  rw [tail_integrating_factor]
  have hf := (tailShape_pos d v).ne'
  have hden : 1 - d.rho ≠ 0 := by linarith [d.rho_lt_half]
  field_simp [hf, hden]

def tailNumerator (d : TailData) (t : ℝ) : ℝ :=
  Real.exp (-(1 - d.h) * t) *
    (primitive (weightedTailDerivative d) 3 - primitive (weightedTailDerivative d) t)

def tailLag (d : TailData) (t : ℝ) : ℝ := tailNumerator d t / tailShape d t

/--
@isnad1 id=contdiff.0h1v.s5.c552a605caca from=translated src=- shape=1e5679e5 vocab=c03f69b6
-/
theorem tailNumerator_contDiff (d : TailData) : ContDiff ℝ ∞ (tailNumerator d) :=
  (contDiff_const.mul contDiff_id).exp.mul
    (contDiff_const.sub (primitive_contDiff (weightedTailDerivative_contDiff d)))

/--
@isnad1 id=contdiff.0h1v.s5.d364feac0e10 from=translated src=- shape=1e5679e5 vocab=4d26735f
-/
theorem tailLag_contDiff (d : TailData) : ContDiff ℝ ∞ (tailLag d) :=
  (tailNumerator_contDiff d).div (tailShape_contDiff d) (fun t => (tailShape_pos d t).ne')

/--
@isnad1 id=hasderiv.0h2v.s6.5c61173638cf from=translated src=- shape=cea97deb vocab=e9f3616a
-/
theorem tailNumerator_hasDerivAt (d : TailData) (t : ℝ) :
    HasDerivAt (tailNumerator d)
      (-(1 - d.h) * tailNumerator d t - tailShapeDeriv d t) t := by
  have h := (((hasDerivAt_id t).const_mul (-(1 - d.h))).exp).mul
    ((hasDerivAt_const t (primitive (weightedTailDerivative d) 3)).sub
      (primitive_hasDerivAt (weightedTailDerivative_contDiff d).continuous t))
  have he : Real.exp (-(1 - d.h) * t) * Real.exp ((1 - d.h) * t) = 1 := by
    rw [← Real.exp_add]
    convert! Real.exp_zero using 1 ; ring_nf
  convert! h using 1
  dsimp [tailNumerator, weightedTailDerivative]
  nlinarith [congrArg (fun x : ℝ => x * tailShapeDeriv d t) he]

/--
@isnad1 id=hasderiv.0h2v.s6.5a5de7f5a827 from=translated src=- shape=0501e72a vocab=cedbd07f
-/
theorem tailLag_hasDerivAt (d : TailData) (t : ℝ) :
    HasDerivAt (tailLag d)
      (-tailRate d t * tailLag d t - tailShapeDeriv d t / tailShape d t) t := by
  have h := (tailNumerator_hasDerivAt d t).div (tailShape_hasDerivAt d t)
    (tailShape_pos d t).ne'
  have hf := (tailShape_pos d t).ne'
  convert! h using 1
  dsimp [tailLag, tailRate, tailLogSlope]
  field_simp [hf] ; ring

/--
@isnad1 id=eq.0h2v.s6.fdedd3420953 from=translated src=- shape=061735ab vocab=9d59137a
-/
theorem tailLag_equation (d : TailData) (t : ℝ) :
    deriv (tailLag d) t + (1 + tailLogSlope d t) * tailLag d t =
      -tailLogSlope d t - d.h := by
  rw [(tailLag_hasDerivAt d t).deriv]
  unfold tailRate tailLogSlope
  ring

/--
@isnad1 id=eq.0h1v.s3.5af03fc4ebcb from=translated src=- shape=f017b39a vocab=9adc971a
-/
theorem tailLag_initial (d : TailData) : tailLag d 0 = tailDebt d := by
  simp [tailLag, tailNumerator, weightedTailDerivative, primitive, tailDebt,
    tailShape_early d (show (0 : ℝ) ≤ 1 by norm_num)]

/--
@isnad1 id=eq.0h1v.s4.88707aa2723d from=translated src=- shape=9b4d794a vocab=bc817ec6
-/
theorem tailLag_terminal (d : TailData) : tailLag d 3 = 0 := by
  simp [tailLag, tailNumerator]

/--
@isnad1 id=le.1h2v.s4.c6cd6f9eb9fe from=translated src=- shape=c64062be vocab=8c49a1c8
-/
theorem tailLag_nonneg (d : TailData) {t : ℝ} (ht : t ≤ 3) : 0 ≤ tailLag d t := by
  have hc := (weightedTailDerivative_contDiff d).continuous
  have hdiff : primitive (weightedTailDerivative d) 3 - primitive (weightedTailDerivative d) t =
      ∫ v in t..3, weightedTailDerivative d v := by
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t 3)
    unfold primitive
    linarith
  unfold tailLag tailNumerator
  rw [hdiff]
  apply div_nonneg _ (tailShape_pos d t).le
  apply mul_nonneg (Real.exp_pos _).le
  exact intervalIntegral.integral_nonneg ht
    (fun v _ => mul_nonneg (Real.exp_pos _).le (tailShapeDeriv_nonneg d v))

def holdLag (d : TailData) (t : ℝ) : ℝ :=
  releaseLag d d.rampEnd * Real.exp (-(1 - d.h) * t)

/--
@isnad1 id=hasderiv.0h2v.s5.b687ba017f0c from=translated src=- shape=c6ac900a vocab=39792a72
-/
theorem holdLag_hasDerivAt (d : TailData) (t : ℝ) :
    HasDerivAt (holdLag d) (-(1 - d.h) * holdLag d t) t := by
  convert! (((hasDerivAt_id t).const_mul (-(1 - d.h))).exp).const_mul
    (releaseLag d d.rampEnd) using 1 ; simp [holdLag] ; ring

/--
@isnad1 id=eq.0h2v.s6.d14b10e11cc8 from=translated src=- shape=c2782af5 vocab=544ae22b
-/
theorem holdLag_equation (d : TailData) (t : ℝ) :
    deriv (holdLag d) t + (1 - d.h) * holdLag d t = 0 := by
  rw [(holdLag_hasDerivAt d t).deriv]
  ring

/--
@isnad1 id=and.0h1v.s4.20a8eac68cc8 from=translated src=- shape=bd81ddc4 vocab=6df1e1ea
-/
theorem holdLag_matches (d : TailData) :
    holdLag d 0 = releaseLag d d.rampEnd ∧ holdLag d (decayHold d) = tailLag d 0 := by
  constructor
  · simp [holdLag]
  · rw [tailLag_initial]
    exact decayHold_hits_target d

/-- Every existing core has the scalar parameters used in this tail construction.-/
def tailDataOfCore (c : OutgoingSchedule.Parameters) : TailData where
  core := c
  h := c.lam / 4
  h_pos := div_pos c.lam_pos (by norm_num)
  h_small := by linarith [c.lam_pos]

/-! ## The exact flattening slope and the unchanged axial histories -/

def flatteningSlope (d : TailData) (y eta : ℝ) : ℝ :=
  -d.core.lam + (deriv sigma ((y - d.core.endpoint) / flattenLength) / flattenLength) *
    (logShape eta - Real.log 2)

/--
@isnad1 id=and.1h3v.s6.8f236ca14fad from=translated src=- shape=d926aeec vocab=0b0958af
-/
theorem flatteningSlope_bounds (d : TailData) (y eta : ℝ) (heta : eta ^ 2 ≤ 1) :
    -d.core.lam - 1 / 10 ≤ flatteningSlope d y eta ∧
      flatteningSlope d y eta ≤ -d.core.lam := by
  have hJ0 : 0 ≤ logShape eta := Real.log_nonneg (by nlinarith [sq_nonneg eta])
  have hJ1 : logShape eta ≤ Real.log 2 :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hD0 := sigma_derivative_nonneg ((y - d.core.endpoint) / flattenLength)
  have hD1 := sigma_derivative_le ((y - d.core.endpoint) / flattenLength)
  have hS : 0 ≤ stepBound := le_trans (by norm_num) stepBound_ge_one
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprod : deriv sigma ((y - d.core.endpoint) / flattenLength) *
      (Real.log 2 - logShape eta) ≤ stepBound * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_right hD1 (sub_nonneg.mpr hJ1)
    nlinarith [mul_nonneg hS hJ0]
  have hlen : stepBound * Real.log 2 ≤ flattenLength / 10 := by
    unfold flattenLength
    nlinarith
  have hquot : (deriv sigma ((y - d.core.endpoint) / flattenLength) *
      (Real.log 2 - logShape eta)) / flattenLength ≤ 1 / 10 := by
    apply (div_le_iff₀ flattenLength_pos).mpr
    linarith
  have hid : (deriv sigma ((y - d.core.endpoint) / flattenLength) / flattenLength) *
      (logShape eta - Real.log 2) =
      -(deriv sigma ((y - d.core.endpoint) / flattenLength) *
        (Real.log 2 - logShape eta) / flattenLength) := by ring
  have hsign := mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg hD0 flattenLength_pos.le) (sub_nonpos.mpr hJ1)
  unfold flatteningSlope
  constructor
  · rw [hid]
    linarith
  · linarith

/--
@isnad1 id=hasderiv.1h3v.s6.0ea8e94be14c from=translated src=- shape=8009ea73 vocab=88039434
-/
theorem flattened_hasDerivAt (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : d.core.endpoint ≤ y) :
    HasDerivAt (fun t => flattened d (t, eta))
      (flattened d (y, eta) * (flatteningSlope d y eta - 1 / 2)) y := by
  have hbase := (radialAmplitude_hasDerivAt d.core.P d.core.dropLength d.core.lam y).mul_const (shape eta)
  have hs := (sigma_contDiff.differentiable (by simp)
    ((y - d.core.endpoint) / flattenLength)).hasDerivAt
  have hstep := hs.comp y (((hasDerivAt_id y).sub_const d.core.endpoint).div_const flattenLength)
  have hf := (hstep.mul_const (logShape eta - Real.log 2)).exp
  have hhold : d.core.dropLength + 2 ≤ y := (coreEndpoint_ge_hold d).trans hy
  have hl := slope_hold d.core.dropLength_pos.le hhold (lam := d.core.lam)
  convert! hbase.mul hf using 1
  dsimp [flattened, angular, flattenFactor, flatteningSlope]
  rw [hl]
  ring

/--
@isnad1 id=hasderiv.1h3v.s6.eeef95438239 from=translated src=- shape=44fcf3f5 vocab=4d20c0bd
-/
theorem flattened_log_hasDerivAt (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : d.core.endpoint ≤ y) :
    HasDerivAt (fun t => Real.log (flattened d (t, eta)))
      (flatteningSlope d y eta - 1 / 2) y := by
  have hf := (flattened_pos d (y, eta)).ne'
  convert! (flattened_hasDerivAt d eta hy).log hf using 1
  field_simp

def extendedAngularMoment (d : TailData) (amp : ℝ → ℝ) (eta y : ℝ) : ℝ :=
  (5 / 2) * Real.sqrt 2 * d.core.P * eta * shape eta +
    ∫ t in (0 : ℝ)..y,
      Real.sqrt 2 * Real.exp (3 * t / 2) * finalAngular d (t, eta) * axial d.core amp (t, eta)

/--
@isnad1 id=hasderiv.1h2v.s6.7ee1c597da9a from=translated src=- shape=2f746dd7 vocab=97cbc5a9
-/
theorem carrier_hasDerivAt (d : TailData) {y : ℝ} (hy : d.releaseStart ≤ y) :
    HasDerivAt (carrier d)
      (carrier d y * (releaseSlope d (y - d.releaseStart) - 1 / 2)) y := by
  have hbase := (radialAmplitude_hasDerivAt d.core.P d.core.dropLength d.core.lam y).div_const 2
  have hprim := primitive_hasDerivAt (g := fun t => releaseSlope d t + d.core.lam)
    ((releaseSlope_contDiff d).continuous.add continuous_const) (y - d.releaseStart)
  have hshift := hprim.comp y ((hasDerivAt_id y).sub_const d.releaseStart)
  have h := hbase.mul hshift.exp
  have hhold : d.core.dropLength + 2 ≤ y := by
    have h0 := coreEndpoint_ge_hold d
    dsimp [OutgoingSchedule.Parameters.holdStart] at h0
    linarith [flattenEnd_gt_core d, releaseStart_gt_flattenEnd d]
  have hs := slope_hold d.core.dropLength_pos.le hhold (lam := d.core.lam)
  convert! h using 1
  dsimp [carrier, releaseAdjustment]
  rw [hs]
  ring

def profileSlope (d : TailData) (y : ℝ) : ℝ :=
  releaseSlope d (y - d.releaseStart) + tailShapeDeriv d (y - tailStart d) / tailShape d (y - tailStart d)

/--
@isnad1 id=eq.1h2v.s4.e9b74783d69d from=translated src=- shape=46de5c53 vocab=b7007289
-/
theorem profileSlope_tail (d : TailData) {y : ℝ} (hy : tailStart d ≤ y) :
    profileSlope d y = tailLogSlope d (y - tailStart d) := by
  have ht : d.rampEnd ≤ y - d.releaseStart := by
    dsimp [tailStart] at hy
    linarith [decayHold_pos d]
  unfold profileSlope tailLogSlope
  rw [releaseSlope_late d ht]

/-- The last four log units are available for the separate angular reset.
@isnad1 id=lt.0h1v.s3.3b4290535639 from=translated src=- shape=b9369acb vocab=f3101233
-/
theorem uniformWait_gt_twentyseven (d : TailData) : 27 < d.uniformWait := by
  have h := Real.one_sub_inv_le_log_of_pos (one_div_pos.mpr d.core.lam_pos)
  simp only [one_div, inv_inv] at h
  dsimp [TailData.uniformWait]
  simp only [one_div]
  nlinarith [d.core.lam_lt]

/--
@isnad1 id=eq.2h3v.s6.fbbd097863cc from=translated src=- shape=c960e538 vocab=efcf9e97
-/
theorem finalAngular_last_four (d : TailData) (eta : ℝ) {y : ℝ}
    (hy : d.releaseStart - 4 ≤ y) (hy' : y ≤ d.releaseStart) :
    finalAngular d (y, eta) = radialAmplitude d.core.P d.core.dropLength d.core.lam y / 2 := by
  apply finalAngular_uniform_wait d eta _ hy'
  have hw := uniformWait_gt_twentyseven d
  dsimp [TailData.releaseStart] at hy
  linarith

end NavierStokes.OutgoingTail
