import Tengoku.OpenaiMath.OAI.Analysis.FourierLLogL.Fourier.Dirichlet
/-! # GoodBound from the dyadic lemma -/

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Period
noncomputable section

private lemma center_sub : centerWin ⊆ window := by
  unfold centerWin window; grind

/--
@isnad1 id=eq.4h4v.s6.365545b02895 from=translated src=- shape=401f9638 vocab=a557b1f6
-/
lemma sumReal_integral (ρ : ℝ → ℝ) (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (B : ℝ) (hb : ∀ x, ρ x ≤ B) (hp : Periodic ρ 1) (N : ℕ) (x : ℝ) :
    sumReal (fun y => (ρ y : ℂ)) N x =
      ∫ t in window, (ρ (x-t):ℂ) * centerWin.indicator (dirichlet N) t := by
  have hterm (n : ℤ) :
      (∫ y, (ρ y:ℂ) * phase (-n:ℤ) y ∂μ₁) * phase n x =
        ∫ t in centerWin, (ρ (x-t):ℂ) * phase n t := by
    let p (y : ℝ) := modρ ρ (-n:ℤ) y * phase n x
    have hpp : Periodic p 1 := by
      intro w
      simp only [p,modρ,hp w,phase_periodic (-n) w]
    have H (t : ℝ) : p (x-t) = (ρ (x-t) : ℂ) * phase n t := by
      dsimp only [p, modρ]; push_cast
      rw [mul_assoc, mul_comm (phase _ _), ← phase_sub,
        show x-(x-t)=t by ring]
    rw [← integral_mul_const]
    change (∫ y, p y ∂μ₁) = _
    simp_rw [← H]
    have HH := seg_translate_scale_rev p x (by norm_num : (-(1/2):ℝ)≤1/2)
      (by norm_num : (0:ℝ)<1)
    simp only [one_mul, inv_one, one_smul] at HH
    rw [show x-(-(1/2):ℝ) = (x-1/2)+1 by ring, seg_period_unit p hpp] at HH
    simpa only [centerWin, neg_div] using HH.symm
  have hxρ : Measurable fun t => (ρ (x-t):ℂ) :=
    Complex.continuous_ofReal.measurable.comp (hρ.comp (by fun_prop))
  have heq (t : ℝ) : (ρ (x-t):ℂ)*centerWin.indicator (dirichlet N) t =
      centerWin.indicator (fun t => (ρ (x-t):ℂ)*dirichlet N t) t := by
    by_cases ht : t ∈ centerWin <;> simp [ht]
  unfold sumReal
  simp_rw [hterm,heq]
  rw [setIntegral_indicator (show MeasurableSet centerWin from measurableSet_Ico), inter_eq_right.mpr center_sub]
  unfold dirichlet
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  intro n _
  refine seg_integrable _ (show Measurable (fun t => (ρ (x-t):ℂ)*phase n t)
    from hxρ.mul (phase_cont n).measurable) B _ _ fun t _ => ?_
  simp only [norm_mul, phase_unimod, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (h0 _), mul_one]
  exact hb _

end
end FourierLLogL.Period

end OAI
