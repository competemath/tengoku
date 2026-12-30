/-
Copyright (c) 2024. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.GeneralizedResidueTheory.Residue.MeasureHelpers
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.GeneralizedResidueTheory.Residue

/-!
# Multi-point principal value: measurability and integrability

Measurability and integrability lemmas for the multi-point Cauchy principal value
integrand. Includes the AE-strong-measurability of the cutout integrand on the
"good set" `{t : ∀ s ∈ S, ε < ‖γ t - s‖}`, a domination-by-bound integrability
helper, and a dominated-convergence wrapper specialised to the PV setting.

## Main results

* `aEStronglyMeasurable_of_continuousOn_off_finite` — continuous-off-finite ⇒ AE strongly
  measurable on `Icc a b`.
* `aEStronglyMeasurable_pv_integrand_decomposed` — AE strong measurability for the
  decomposed (regular + residue) cutout integrand.
* `integrableOn_of_bounded_aeMeasurable` — bounded + AE measurable ⇒ integrable on `Icc a b`.
* `tendsto_integral_of_dominated'` — dominated convergence specialised to right
  filters of `ε ↘ 0`.
* `intervalIntegrable_residueTerm` — interval integrability of a single residue term.
* `aEStronglyMeasurable_pv_sum_residue` — measurability of the residue sum integrand.

The dominated-convergence helpers used downstream
(`dominated_convergence_multipoint_helper`, `multipointPV_diff_tendsto`,
`multipointPV_eq_sum_of_integral_zero`) live in
`LeanModularForms.ForMathlib.GeneralizedResidueTheory.Residue.MultipointPV.DominatedConvergence`.
-/
namespace Tengoku.Leanmodularforms end Tengoku.Leanmodularforms open Tengoku.Leanmodularforms
open Complex MeasureTheory Set Filter Topology Metric
open scoped Real Interval

noncomputable section

/-- A function continuous off a finite set is a.e. strongly measurable on `Icc a b`.
@isnad1 id=aestrong.1h4v.s6.b6989af703e6 from=translated src=- shape=b1ab36b8 vocab=2a7d24e1
-/
theorem _root_.Tengoku.Leanmodularforms.aEStronglyMeasurable_of_continuousOn_off_finite {f : ℝ → ℂ} {a b : ℝ} {P : Finset ℝ}
    (hf_cont : ContinuousOn f (Icc a b \ P)) :
    AEStronglyMeasurable f (volume.restrict (Icc a b)) := by
  have hP_meas_zero : volume (↑P ∩ Icc a b) = 0 :=
    (P.finite_toSet.inter_of_left (Icc a b)).measure_zero volume
  have h_disj : Disjoint (Icc a b \ P) (↑P ∩ Icc a b) :=
    Set.disjoint_left.mpr fun _ ⟨_, hx_nP⟩ ⟨hx_P, _⟩ => hx_nP hx_P
  have h_eq : volume.restrict (Icc a b) =
      volume.restrict (Icc a b \ P) + volume.restrict (↑P ∩ Icc a b) := by
    rw [← Measure.restrict_union h_disj
      (P.finite_toSet.measurableSet.inter isClosed_Icc.measurableSet)]
    congr 1; ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]; tauto
  rw [h_eq]
  apply AEStronglyMeasurable.add_measure
    (hf_cont.aestronglyMeasurable
      (isClosed_Icc.measurableSet.diff P.finite_toSet.measurableSet))
  simp only [Measure.restrict_eq_zero.mpr hP_meas_zero]
  exact aestronglyMeasurable_zero_measure f

/--
@isnad1 id=integrab.2h4v.s7.68332bf4282d from=translated src=- shape=f3835b0b vocab=2fac3216
-/
theorem _root_.Tengoku.Leanmodularforms.integrableOn_of_bounded_aeMeasurable {f : ℝ → ℂ} {a b : ℝ} (M : ℝ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hf_bound : ∀ x ∈ Icc a b, ‖f x‖ ≤ M) :
    IntegrableOn f (Icc a b) volume := by
  apply IntegrableOn.of_bound measure_Icc_lt_top hf_meas (max M 0)
  filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with x hx
  calc ‖f x‖ ≤ M := hf_bound x hx
    _ ≤ max M 0 := le_max_left M 0

/--
@isnad1 id=tendsto.4h5v.s8.5a098bb7b540 from=translated src=- shape=93386ef2 vocab=db4a0ad0
-/
theorem _root_.Tengoku.Leanmodularforms.tendsto_integral_of_dominated' {a b : ℝ} {F : ℝ → ℝ → ℂ} {f : ℝ → ℂ} {g : ℝ → ℝ}
    (hF_meas : ∀ ε > 0, AEStronglyMeasurable (F ε) (volume.restrict (Ι a b)))
    (hF_le : ∀ ε > 0, ∀ᵐ t ∂volume, t ∈ Ι a b → ‖F ε t‖ ≤ g t)
    (hg_int : IntervalIntegrable g volume a b)
    (hF_lim : ∀ᵐ t ∂volume, t ∈ Ι a b →
      Tendsto (fun ε => F ε t) (𝓝[>] 0) (𝓝 (f t))) :
    Tendsto (fun ε => ∫ t in a..b, F ε t) (𝓝[>] 0) (𝓝 (∫ t in a..b, f t)) :=
  intervalIntegral.tendsto_integral_filter_of_dominated_convergence g
    (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact hF_meas ε hε)
    (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact hF_le ε hε)
    hg_int hF_lim

/-- Continuous functions on a compact image are bounded.
@isnad1 id=ex.2h4v.s6.e62d89957ddd from=translated src=- shape=4c51d630 vocab=5d68a4f5
-/
lemma _root_.Tengoku.Leanmodularforms.continuousOn_image_bounded {g : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ_cont : ContinuousOn γ (Icc a b)) (hg_cont : ContinuousOn g (γ '' Icc a b)) :
    ∃ Mg : ℝ, ∀ z ∈ γ '' Icc a b, ‖g z‖ ≤ Mg :=
  (isCompact_Icc.image_of_continuousOn hγ_cont).exists_bound_of_continuousOn hg_cont

end
-- Tengoku: root names of this library moved to Tengoku.Leanmodularforms so they do not collide with other libraries (generated)
