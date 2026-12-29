/-
Copyright (c) 2024. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.EllipticPoints
import Tengoku

/-!
# Modular Invariance of Vanishing Order

The order of vanishing `orderOfVanishingAt'` is invariant under the full modular group SL₂(ℤ).
This follows from T-periodicity `f(z+1) = f(z)` and the S-identity `f(-1/z) = z^k f(z)`.

We also provide:
* `modularFormCompOfComplex` — coercion of modular form to ℂ → ℂ
* `fdBox` and `modularForm_finitely_many_zeros_in_fdBox` — finiteness of zeros
* Cusp nonvanishing (`exists_height_cusp_nonvanishing`)
-/
namespace Tengoku.Leanmodularforms end Tengoku.Leanmodularforms open Tengoku.Leanmodularforms
open Complex Set Filter Topology CongruenceSubgroup
open scoped Real UpperHalfPlane ModularForm Modular MatrixGroups

noncomputable section

variable {k : ℤ} (f : ModularForm (Gamma 1) k)

/-- The composition of a modular form with `ofComplex`, for contour integration.-/
abbrev _root_.Tengoku.Leanmodularforms.modularFormCompOfComplex : ℂ → ℂ := f ∘ UpperHalfPlane.ofComplex

/-- An open box containing the truncated fundamental domain.-/
def _root_.Tengoku.Leanmodularforms.fdBox (M : ℝ) : Set ℂ := {z : ℂ | -1 < z.re ∧ z.re < 1 ∧ (1:ℝ)/2 < z.im ∧ z.im < M}

/--
@isnad1 id=lt.1h2v.s4.fbf2421255a9 from=translated src=- shape=d9bd9ecf vocab=faec9f8e
-/
lemma _root_.Tengoku.Leanmodularforms.fdBox_im_pos {M : ℝ} {z : ℂ} (hz : z ∈ fdBox M) : 0 < z.im := by
  linarith [hz.2.2.1]

/-- The cusp function of a nonzero modular form is not identically zero near 0.
@isnad1 id=not.1h2v.s10.9cad9f00d8db from=translated src=- shape=666fa749 vocab=8133b3a8
-/
theorem _root_.Tengoku.Leanmodularforms.cuspFunction_not_eventually_zero (hf : f ≠ 0) :
    ¬∀ᶠ q in 𝓝 (0 : ℂ), UpperHalfPlane.cuspFunction (1 : ℝ) (⇑f) q = 0 := by
  intro h_freq
  have hMC : ModularFormClass (ModularForm (Gamma 1) k) 𝒮ℒ k :=
    Gamma_one_coe_eq_SL ▸ inferInstance
  have h_diff : DifferentiableOn ℂ (UpperHalfPlane.cuspFunction (1 : ℝ) (⇑f))
      (Metric.ball 0 1) := fun q hq =>
    (ModularFormClass.differentiableAt_cuspFunction f
      (by norm_num : (0 : ℝ) < 1) one_mem_strictPeriods_SL
      (by rwa [Metric.mem_ball, dist_zero_right] at hq)).differentiableWithinAt
  have h_eqOn : EqOn (UpperHalfPlane.cuspFunction (1 : ℝ) (⇑f)) 0 (Metric.ball 0 1) :=
    (h_diff.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball 0 1).isPreconnected (Metric.mem_ball_self (by norm_num : (0:ℝ) < 1)) h_freq
  apply hf
  ext τ
  simp only [FunLike.coe_zero, Pi.zero_apply]
  rw [← SlashInvariantFormClass.eq_cuspFunction f τ one_mem_strictPeriods_SL
    (by norm_num : (1:ℝ) ≠ 0)]
  exact h_eqOn (by
    rw [Metric.mem_ball, dist_zero_right]
    exact_mod_cast UpperHalfPlane.norm_qParam_lt_one 1 τ)

/-- For a nonzero modular form, the cusp function is eventually nonzero near 0.
@isnad1 id=eventual.1h2v.s10.66c5337e1bd4 from=translated src=- shape=f1a5447c vocab=b562472e
-/
theorem _root_.Tengoku.Leanmodularforms.cuspFunction_eventually_ne_zero (hf : f ≠ 0) :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ),
      UpperHalfPlane.cuspFunction (1 : ℝ) (⇑f) q ≠ 0 :=
  have hMC : ModularFormClass (ModularForm (Gamma 1) k) 𝒮ℒ k :=
    Gamma_one_coe_eq_SL ▸ inferInstance
  (ModularFormClass.analyticAt_cuspFunction_zero f (by norm_num : (0 : ℝ) < 1)
    one_mem_strictPeriods_SL).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (cuspFunction_not_eventually_zero f hf)

/-- Existence of a nonvanishing radius for the cusp function.
@isnad1 id=ex.1h2v.s10.ae1f77a87f2f from=translated src=- shape=9d221666 vocab=b7540847
-/
theorem _root_.Tengoku.Leanmodularforms.exists_radius_cusp_nonvanishing (hf : f ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ q : ℂ, q ∈ Metric.closedBall (0 : ℂ) r →
      q ≠ 0 → UpperHalfPlane.cuspFunction (1 : ℝ) (⇑f) q ≠ 0 := by
  obtain ⟨s, hs_prop, hs_open, hs_zero⟩ := eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (cuspFunction_eventually_ne_zero f hf))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hs_open 0 hs_zero
  exact ⟨r / 2, by linarith, fun q hq hq_ne =>
    hs_prop q (hr_ball (lt_of_le_of_lt (Metric.mem_closedBall.mp hq) (by linarith)))
      (mem_compl_singleton_iff.mpr hq_ne)⟩

/-- Convert a q-radius to a FD boundary height.-/
noncomputable def _root_.Tengoku.Leanmodularforms.heightOfRadius (r : ℝ) : ℝ := -Real.log r / (2 * Real.pi)

/-- For a nonzero modular form, there exists `H > √3/2` with cusp nonvanishing.
@isnad1 id=ex.1h2v.s10.83c2b43fcd36 from=translated src=- shape=02b1497b vocab=a4af65cc
-/
theorem _root_.Tengoku.Leanmodularforms.exists_height_cusp_nonvanishing (hf : f ≠ 0) :
    ∃ H : ℝ, Real.sqrt 3 / 2 < H ∧
      ∀ q : ℂ, q ∈ Metric.closedBall (0 : ℂ) (Real.exp (-2 * Real.pi * H)) →
        q ≠ 0 → UpperHalfPlane.cuspFunction (1 : ℝ) (⇑f) q ≠ 0 := by
  obtain ⟨r, hr_pos, hr_nonvan⟩ := exists_radius_cusp_nonvanishing f hf
  let H₀ := max (heightOfRadius r) (Real.sqrt 3 / 2 + 1)
  refine ⟨H₀, (by linarith : Real.sqrt 3 / 2 < Real.sqrt 3 / 2 + 1).trans_le
    (le_max_right _ _), fun q hq hq_ne => ?_⟩
  apply hr_nonvan q _ hq_ne
  apply Metric.closedBall_subset_closedBall _ hq
  have hH₀_ge : heightOfRadius r ≤ H₀ := le_max_left _ _
  calc Real.exp (-2 * Real.pi * H₀)
      ≤ Real.exp (-2 * Real.pi * heightOfRadius r) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    _ = r := by
        rw [show -2 * Real.pi * heightOfRadius r = Real.log r by
          unfold heightOfRadius; field_simp]
        exact Real.exp_log hr_pos

/-- Height monotonicity for cusp nonvanishing.
@isnad1 id=ne.4h5v.s9.43182256d0e4 from=translated src=- shape=483fa8e7 vocab=6db6b775
-/
lemma _root_.Tengoku.Leanmodularforms.cusp_nonvanishing_height_mono {H₁ H₂ : ℝ} (hH : H₁ ≤ H₂)
    (h : ∀ q ∈ Metric.closedBall (0 : ℂ) (Real.exp (-2 * Real.pi * H₁)), q ≠ 0 →
      UpperHalfPlane.cuspFunction (1 : ℝ) (⇑f) q ≠ 0) :
    ∀ q ∈ Metric.closedBall (0 : ℂ) (Real.exp (-2 * Real.pi * H₂)), q ≠ 0 →
      UpperHalfPlane.cuspFunction (1 : ℝ) (⇑f) q ≠ 0 :=
  fun q hq hq_ne => h q (Metric.closedBall_subset_closedBall
    (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) hq) hq_ne

end
-- Tengoku: root names of this library moved to Tengoku.Leanmodularforms so they do not collide with other libraries (generated)
