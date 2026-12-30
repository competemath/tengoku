import Tengoku.NavierStokesEuler.Euler.LpBochnerRealization
import Tengoku.Seed.MeasureTheory.Integral.Bochner.Basic
import Tengoku.Seed.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-! Actual integration of uniformly L²-bounded parameter families.
The result is proved directly on raw jointly measurable representatives,
without assuming a pre-existing Bochner path in the L² space. -/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace EulerLpParameterIntegral

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/--
@isnad1 id=eq.1h4v.s7.4c00c848d34a from=translated src=- shape=f681cdec vocab=d6588bbe
-/
theorem integral_norm_sq_eq (μ : Measure α) (f : α → E) (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖^2 ∂μ) = (eLpNorm f 2 μ).toReal^2 := by
  have he := EulerLpBochnerRealization.norm_sq_eq_integral (hf.toLp f)
  rw [Lp.norm_toLp] at he
  apply Eq.trans _ he.symm
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-- Bochner Cauchy--Schwarz against the constant function one.
@isnad1 id=le.1h4v.s7.6e56f586c41a from=translated src=- shape=c2e9d9dd vocab=9167289d
-/
theorem norm_integral_sq_le (ν : Measure α) [IsFiniteMeasure ν]
    (f : α → E) (hf : MemLp f 2 ν) :
    ‖∫ s, f s ∂ν‖^2 ≤ ν.real univ*(∫ s, ‖f s‖^2 ∂ν) := by
  have hp : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hn : MemLp (fun s => ‖f s‖) (ENNReal.ofReal (2 : ℝ)) ν := by simpa using hf.norm
  have ho : MemLp (fun _ : α => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) ν := memLp_const 1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hp
    (Eventually.of_forall (fun s => norm_nonneg (f s)))
    (Eventually.of_forall (fun _ => show (0 : ℝ) ≤ 1 by norm_num)) hn ho
  have hi : (∫ s, ‖f s‖ ∂ν) ≤
      Real.sqrt (∫ s, ‖f s‖^2 ∂ν)*Real.sqrt (ν.real univ) := by
    simpa only [mul_one, Real.rpow_two, Real.one_rpow, integral_const,
      smul_eq_mul, Real.sqrt_eq_rpow, one_pow] using h
  have hb := (norm_integral_le_integral_norm f).trans hi
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  simpa only [mul_pow,
    Real.sq_sqrt (integral_nonneg (fun s => sq_nonneg ‖f s‖)),
    Real.sq_sqrt (measureReal_nonneg : 0 ≤ ν.real univ), mul_comm] using hs

end EulerLpParameterIntegral
