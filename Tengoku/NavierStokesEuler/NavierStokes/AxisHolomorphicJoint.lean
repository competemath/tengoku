import Tengoku.NavierStokesEuler.NavierStokes.AxisHolomorphic
import Tengoku.NavierStokesEuler.NavierStokes.HolomorphicFamily

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Joint smoothness of the actual holomorphic axis profile

The uniform bounds for the next radial derivative imply continuity in the
supremum norm on every closed parameter disk. A uniform mean-value remainder
then identifies the actual derivative of the disk-valued curve. Iterating this
argument and using the fixed-contour holomorphic-family theorem proves joint
real smoothness of the constructed extension.
-/

noncomputable section

open Set Metric Filter Asymptotics
open scoped Topology ContDiff
open NavierStokes.AxisCoefficientSpace NavierStokes.AxisEvaluation
open NavierStokes.AxisHolomorphic NavierStokes.CauchyRestriction

namespace NavierStokes.AxisHolomorphicJoint

/-- A continuous derivative in the supremum norm and the actual coordinate
derivatives give the actual derivative of a compact-family curve.
@isnad1 id=hasderiv.4h6v.s8.b7c8223fd065 from=translated src=- shape=f0615275 vocab=d30800f7
-/
theorem hasDerivAt_compactFamily {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set ℝ} (hS : IsOpen S) (V V' : ℝ → C(K, E))
    (hc : ContinuousOn V' S)
    (hd : ∀ y ∈ S, ∀ z : K, HasDerivAt (fun q => V q z) (V' y z) y)
    {y : ℝ} (hy : y ∈ S) : HasDerivAt V (V' y) y := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  apply isLittleO_iff.mpr
  intro ε hε
  have hsmall : ∀ᶠ q in 𝓝 y, ‖V' q - V' y‖ < ε := by
    simpa only [dist_eq_norm] using
      (Metric.tendsto_nhds.mp (hc.continuousAt (hS.mem_nhds hy)) ε hε)
  have hin : ∀ᶠ q in 𝓝 y, q ∈ S := hS.mem_nhds hy
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp (hin.and hsmall)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with v hv
  have hyv : y + v ∈ ball y δ := by
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hv
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg v))).mpr
  intro z
  simp only [sub_apply, smul_apply]
  have hder : ∀ q ∈ ball y δ,
      HasDerivWithinAt (fun q => V q z - q • V' y z)
        (V' q z - V' y z) (ball y δ) q := by
    intro q hq
    simpa only [one_smul, id_eq] using
      ((hd q (hnear hq).1 z).fun_sub ((hasDerivAt_id q).smul_const (V' y z))).hasDerivWithinAt
  have hbound : ∀ q ∈ ball y δ, ‖V' q z - V' y z‖ ≤ ε := by
    intro q hq
    exact ((V' q - V' y).norm_coe_le_norm z).trans (hnear hq).2.le
  have hmean := (convex_ball y δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    hder hbound (mem_ball_self hδ) hyv
  have heq : V (y + v) z - V y z - v • V' y z =
      (V (y + v) z - (y + v) • V' y z) - (V y z - y • V' y z) := by
    rw [add_smul]
    abel
  rw [heq]
  simpa only [add_sub_cancel_left] using hmean

/-- The actual holomorphic profile restricted to a closed parameter disk.
The zero fallback in `family` is used only outside the proved radial domain.-/
noncomputable def diskProfile (I : Window) (ε : ℝ) (A : AxisSpace I ε)
    (c : ℂ) (σ : ℝ) (k : ℕ) : ℝ → C(Disk c σ, ℂ) :=
  CompactSmoothFamily.family (closedBall c σ)
    (fun p : ℝ × ℂ => complexProfile I ε A k p.1 p.2)

/-- The jointly smooth extension is exactly the original real radial jet on
the real slice, rather than a separately selected continuation.
@isnad1 id=eq.0h6v.s8.beebf3bdf125 from=translated src=- shape=a856e240 vocab=da02c055
-/
theorem complexProfile_joint_real_agreement (I : Window) (ε : ℝ)
    (A : AxisSpace I ε) (k : ℕ) (Y x : ℝ) :
    complexProfile I ε A k Y (x : ℂ) = (mixedSeries I ε A k 0 (Y, x) : ℂ) :=
  complexProfile_ofReal I ε A k Y x

/--
@isnad1 id=eq.0h5v.s8.dfd52d3c9ef7 from=translated src=- shape=31a0317c vocab=fda91015
-/
theorem complexProfile_joint_zero_real_agreement (I : Window) (ε : ℝ)
    (A : AxisSpace I ε) (Y x : ℝ) :
    complexProfile I ε A 0 Y (x : ℂ) = (profile I ε A (Y, x) : ℂ) :=
  complexProfile_zero_ofReal I ε A Y x

end NavierStokes.AxisHolomorphicJoint
