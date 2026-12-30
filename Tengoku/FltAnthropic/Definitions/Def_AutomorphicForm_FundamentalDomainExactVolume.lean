import Tengoku
import Tengoku.FltAnthropic.Definitions.Def_AutomorphicForm_EisensteinScattering
import Tengoku.FltAnthropic.Definitions.Def_AutomorphicForm_FundamentalDomainVolume

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

open MeasureTheory Set ModularGroup UpperHalfPlane
open scoped MatrixGroups Modular Pointwise NNReal ENNReal

noncomputable section

namespace FLT.FundamentalDomainExactVolume

private lemma density_eq_ofReal_rpow {y : ℝ} (hy : 0 < y) :
    (((1 / ‖y‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (y ^ (-2 : ℝ)) := by
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  push_cast
  rw [Real.norm_eq_abs, abs_of_pos hy,
    show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy.le, Real.rpow_natCast,
    one_div, inv_pow]

/--
@isnad1 id=eq.1h1v.s6.aeb297359491 from=translated src=- shape=c59cf1d0 vocab=1dd4f94f
-/
theorem setLIntegral_Ici_density {c : ℝ} (hc : 0 < c) :
    ∫⁻ y in Set.Ici c, (((1 / ‖y‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal c⁻¹ := by

  rw [← MeasureTheory.setLIntegral_congr
    (MeasureTheory.Ioi_ae_eq_Ici' (measure_singleton c))]

  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi
    (fun y (hy : y ∈ Set.Ioi c) => density_eq_ofReal_rpow (hc.trans hy))]

  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hc)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall
        (fun y hy => Real.rpow_nonneg (le_of_lt (hc.trans hy)) _)))]
  rw [integral_Ioi_rpow_of_lt (by norm_num) hc]
  norm_num [Real.rpow_neg_one]

private lemma arcsin_one_half : Real.arcsin (1 / 2) = Real.pi / 6 := by
  rw [← Real.sin_pi_div_six]
  exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private lemma continuousOn_inv_sqrt :
    ContinuousOn (fun x : ℝ => (Real.sqrt (1 - x ^ 2))⁻¹)
      (Set.uIcc (-(1 / 2) : ℝ) (1 / 2)) := by
  apply ContinuousOn.inv₀
  · exact (Real.continuous_sqrt.comp (by fun_prop)).continuousOn
  · intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2)] at hx
    have hx2 : x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      apply sq_le_sq'
      · linarith [hx.1]
      · linarith [hx.2]
    have hpos : (0 : ℝ) < 1 - x ^ 2 := by nlinarith
    exact ne_of_gt (Real.sqrt_pos.mpr hpos)

/--
@isnad1 id=eq.0h0v.s6.8f826e797404 from=translated src=- shape=c4e8b4fa vocab=cf38d3f3
-/
theorem integral_inv_sqrt_one_sub_sq :
    ∫ x in (-(1 / 2) : ℝ)..(1 / 2), (Real.sqrt (1 - x ^ 2))⁻¹ = Real.pi / 3 := by
  have hderiv : ∀ x ∈ Set.uIcc (-(1 / 2) : ℝ) (1 / 2),
      HasDerivAt Real.arcsin (Real.sqrt (1 - x ^ 2))⁻¹ x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2)] at hx
    have h₁ : x ≠ -1 := by intro h; rw [h] at hx; have := hx.1; norm_num at this
    have h₂ : x ≠ 1 := by intro h; rw [h] at hx; have := hx.2; norm_num at this
    simpa [one_div] using Real.hasDerivAt_arcsin h₁ h₂
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    continuousOn_inv_sqrt.intervalIntegrable]
  rw [Real.arcsin_neg, arcsin_one_half]
  ring

def lowerArc (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

/--
@isnad1 id=lt.1h1v.s6.6be07602470a from=translated src=- shape=1b0e00c4 vocab=0c60ca31
-/
lemma lowerArc_pos {x : ℝ} (hx : x ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)) : 0 < lowerArc x := by
  have hx2 : x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    apply sq_le_sq'
    · linarith [hx.1]
    · linarith [hx.2]
  have hpos : (0 : ℝ) < 1 - x ^ 2 := by nlinarith
  exact Real.sqrt_pos.mpr hpos

def regionD : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) ∧ lowerArc p.1 ≤ p.2}

/--
@isnad1 id=eq.0h0v.s5.ce7bb010b133 from=translated src=- shape=dbb05052 vocab=12b97eb9
-/
lemma image_image_fd :
    Complex.measurableEquivRealProd '' (UpperHalfPlane.coe '' 𝒟) = regionD := by
  ext p
  constructor
  · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨hnorm, hre⟩ := hz
    have him : (0 : ℝ) < z.im := z.im_pos
    have hxIcc : z.re ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := by
      rcases abs_le.mp hre with ⟨h₁, h₂⟩
      exact ⟨by linarith, h₂⟩
    refine ⟨?_, ?_⟩
    · simpa only [Complex.measurableEquivRealProd_apply, UpperHalfPlane.coe_re] using hxIcc
    ·
      have hsq : 1 - z.re ^ 2 ≤ z.im ^ 2 := by
        rw [Complex.normSq_apply] at hnorm
        simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hnorm
        nlinarith
      simp only [Complex.measurableEquivRealProd_apply, UpperHalfPlane.coe_re,
        UpperHalfPlane.coe_im]
      calc lowerArc z.re ≤ Real.sqrt (z.im ^ 2) := Real.sqrt_le_sqrt hsq
        _ = z.im := by rw [Real.sqrt_sq him.le]
  · rintro ⟨hx, hy⟩
    have hypos : (0 : ℝ) < p.2 := lt_of_lt_of_le (lowerArc_pos hx) hy

    have h1x : (0 : ℝ) ≤ 1 - p.1 ^ 2 := by
      have hx2 : p.1 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        apply sq_le_sq'
        · linarith [hx.1]
        · linarith [hx.2]
      nlinarith

    have himC : (0 : ℝ) < (Complex.measurableEquivRealProd.symm p).im := by
      rw [Complex.measurableEquivRealProd_symm_apply]
      exact hypos
    refine ⟨Complex.measurableEquivRealProd.symm p,
      ⟨⟨Complex.measurableEquivRealProd.symm p, himC⟩, ⟨?_, ?_⟩, rfl⟩,
      Complex.measurableEquivRealProd.apply_symm_apply p⟩
    ·
      rw [Complex.normSq_apply]
      show (1 : ℝ) ≤ (Complex.measurableEquivRealProd.symm p).re *
        (Complex.measurableEquivRealProd.symm p).re +
        (Complex.measurableEquivRealProd.symm p).im *
        (Complex.measurableEquivRealProd.symm p).im
      rw [Complex.measurableEquivRealProd_symm_apply]
      have hsq : 1 - p.1 ^ 2 ≤ p.2 ^ 2 := by
        calc 1 - p.1 ^ 2 = lowerArc p.1 ^ 2 := (Real.sq_sqrt h1x).symm
          _ ≤ p.2 ^ 2 := by
              apply pow_le_pow_left₀ (Real.sqrt_nonneg _) hy
      nlinarith
    ·
      show |(⟨Complex.measurableEquivRealProd.symm p, himC⟩ : ℍ).re| ≤ (1 : ℝ) / 2
      have : (⟨Complex.measurableEquivRealProd.symm p, himC⟩ : ℍ).re = p.1 := by
        show (Complex.measurableEquivRealProd.symm p).re = p.1
        rw [Complex.measurableEquivRealProd_symm_apply]
      rw [this]
      exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩

private def densityP (p : ℝ × ℝ) : ℝ≥0∞ := (((1 / ‖p.2‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞)

end FLT.FundamentalDomainExactVolume

end
