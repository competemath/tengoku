import Tengoku.Nlalib.NLAlib.ForMathlib.Analysis.Complex.HirschmanRadial
import Tengoku.Seed.Topology.Order.IsLUB

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# The actual strip boundary limit of regularized disk averages

Dominated convergence is applied after the explicit arctangent parametrization.
The only exceptional finite parameter maps to zero in the upper half-plane.
Source: Sutter--Berta--Tomamichel, arXiv:1604.03023v3, Appendix D.
-/

noncomputable section

open Real Set Metric MeasureTheory Filter
open scoped Topology

namespace Complex

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 1600000 in
/-- Regularized logarithmic disk averages converge to the actual boundary
average, for a bounded function continuous only on the closed strip.
@isnad1 id=tendsto.7h5v.s8.2dcea226e5f8 from=translated src=- shape=e1daa959 vocab=80b6abcf
-/
theorem tendsto_circleAverage_regularizedLogNorm_hirschman {r B ε : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) {g : ℂ → ℂ}
    (hg : ContinuousOn g (HadamardThreeLines.verticalClosedStrip 0 1))
    (hB : 0 ≤ B)
    (hbound : ∀ z ∈ HadamardThreeLines.verticalClosedStrip 0 1, ‖g z‖ ≤ B)
    (hε : 0 < ε) {ρ : ℕ → ℝ} (hρ : ∀ n, ρ n ∈ Ioo (0 : ℝ) 1)
    (hρlim : Tendsto ρ atTop (𝓝 1)) :
    Tendsto (fun n => Real.circleAverage
      (fun z => regularizedLogNorm ε (g (hirschmanDiskToStrip r z))) 0 (ρ n)) atTop
      (𝓝 (Real.circleAverage (fun z => regularizedLogNorm ε
        (g (hirschmanDiskToStrip r z))) 0 1)) := by
  let C := |Real.log ε| + |Real.log (sqrt (B ^ 2 + ε ^ 2))|
  let P := ProbabilityTheory.cauchyPDFReal (0 : ℝ) (1 : NNReal)
  let U (n : ℕ) (q : ℝ) := (ρ n : ℂ) * circleMap 0 1 (hirschmanBoundaryAngle q)
  let W (q : ℝ) := log ((Real.cos (π * r) + Real.sin (π * r) * q : ℝ) : ℂ) * (-I) / (π : ℂ)
  have hU (n : ℕ) (q : ℝ) : U n q ∈ ball (0 : ℂ) 1 := by
    have hn : ‖U n q‖ < 1 := by
      simpa [U, norm_mul, norm_circleMap_zero, abs_of_pos (hρ n).1] using (hρ n).2
    simpa using hn
  have hstrip (n : ℕ) (q : ℝ) :
      hirschmanDiskToStrip r (U n q) ∈ HadamardThreeLines.verticalClosedStrip 0 1 :=
    Ioo_subset_Icc_self (hirschmanDiskToStrip_re_mem_Ioo hr (hU n q))
  have hcont (n : ℕ) : Continuous (fun q : ℝ => regularizedLogNorm ε
      (g (hirschmanDiskToStrip r (U n q)))) :=
    (continuous_regularizedLogNorm hε).comp
      (hg.comp_continuous (continuous_hirschmanDiskToStrip_radial hr (hρ n)) (hstrip n))
  have hlim : ∀ᵐ q : ℝ, Tendsto (fun n => P q * regularizedLogNorm ε
      (g (hirschmanDiskToStrip r (U n q)))) atTop (𝓝 (P q * regularizedLogNorm ε (g (W q)))) := by
    have hs : 0 < Real.sin (π * r) := Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hr.1)
      (by nlinarith [pi_pos, hr.2])
    filter_upwards [volume.ae_ne (-Real.cos (π * r) / Real.sin (π * r))] with q hq
    have hw : Real.cos (π * r) + Real.sin (π * r) * q ≠ 0 := by
      intro h
      apply hq
      apply (eq_div_iff (ne_of_gt hs)).mpr
      linarith
    have hUl : Tendsto (fun n => U n q) atTop
        (𝓝 (circleMap 0 1 (hirschmanBoundaryAngle q))) := by
      have ht := ((continuous_ofReal.tendsto _).comp hρlim).mul_const
        (circleMap 0 1 (hirschmanBoundaryAngle q))
      simp only [ofReal_one, one_mul] at ht
      exact ht.congr' (Eventually.of_forall fun _ => rfl)
    have hφ := tendsto_hirschmanDiskToStrip_boundary hr (fun n => hU n q) hUl hw
    have hgl : Tendsto (fun n => g (hirschmanDiskToStrip r (U n q))) atTop (𝓝 (g (W q))) :=
      (hg _ (hirschmanLog_real_re_mem_Icc _)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hφ, Eventually.of_forall fun n => hstrip n q⟩)
    exact ((continuous_regularizedLogNorm hε).continuousAt.tendsto.comp hgl).const_mul (P q)
  have hDCT := tendsto_integral_of_dominated_convergence (fun q : ℝ => C * P q)
    (fun n => ((ProbabilityTheory.measurable_cauchyPDFReal 0 1).mul (hcont n).measurable).aestronglyMeasurable)
    ((ProbabilityTheory.integrable_cauchyPDFReal 0 (γ := 1)).const_mul C)
    (fun n => ae_of_all _ fun q => by
      have hp : 0 ≤ P q := by dsimp [P, ProbabilityTheory.cauchyPDFReal]; positivity
      dsimp only [Pi.mul_apply, Function.comp_apply]
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hp, Real.norm_eq_abs]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left
        (abs_regularizedLogNorm_le hε hB (hbound _ (hstrip n q))) hp)
    hlim
  have hEq (n : ℕ) : Real.circleAverage
      (fun z => regularizedLogNorm ε (g (hirschmanDiskToStrip r z))) 0 (ρ n) =
      ∫ q : ℝ, P q * regularizedLogNorm ε (g (hirschmanDiskToStrip r (U n q))) := by
    rw [circleAverage_zero_radius_eq_circleAverage_smul,
      circleAverage_eq_integral_hirschmanBoundaryAngle]
    simp_rw [hirschmanBoundaryWeight_eq_cauchy]
    rfl
  have hEqB : Real.circleAverage
      (fun z => regularizedLogNorm ε (g (hirschmanDiskToStrip r z))) 0 1 =
      ∫ q : ℝ, P q * regularizedLogNorm ε (g (W q)) := by
    rw [circleAverage_eq_integral_hirschmanBoundaryAngle]
    simp_rw [hirschmanBoundaryWeight_eq_cauchy]
    congr 1
    funext q
    simp only [hirschmanDiskToStrip, hirschmanDiskToHalfPlane_circleMap_boundary, W, P]
  simpa only [hEq, hEqB, Pi.mul_apply, P] using hDCT

end Complex
