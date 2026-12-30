import Tengoku.Seed.Analysis.Complex.Liouville
import Tengoku.Seed.Topology.ContinuousMap.Compact
import Tengoku.Seed.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Tengoku.Seed.Tactic.FieldSimp
import Tengoku.Seed.Tactic.Linarith
import Tengoku.Seed.Tactic.Positivity
import Tengoku.Seed.Tactic.Ring

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Bounded Cauchy differentiation between closed disks

The operator integrates on a circle of radius `σ - ρ` centered at each point
of the smaller disk. It is defined on all continuous outer-disk functions;
on holomorphic inputs it agrees with the actual complex derivative.
-/

noncomputable section

open Set Metric Complex MeasureTheory
open scoped Topology Interval ContDiff

namespace NavierStokes.CauchyRestriction

abbrev Disk (c : ℂ) (r : ℝ) := ↥(closedBall c r)

/--
@isnad1 id=compacts.0h2v.s5.6cfa8e9aed48 from=translated src=- shape=c57da3d9 vocab=57685bcf
-/
instance diskCompactSpace (c : ℂ) (r : ℝ) : CompactSpace (Disk c r) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall c r)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def inclusion (c : ℂ) {ρ σ : ℝ} (h : ρ ≤ σ) : C(Disk c ρ, Disk c σ) where
  toFun z := ⟨z.1, closedBall_subset_closedBall h z.2⟩
  continuous_toFun := continuous_subtypeVal.subtype_mk _

def restrictionLinear (c : ℂ) {ρ σ : ℝ} (h : ρ ≤ σ) :
    C(Disk c σ, E) →ₗ[ℂ] C(Disk c ρ, E) where
  toFun f := f.comp (inclusion c h)
  map_add' f g := by ext z; rfl
  map_smul' a f := by ext z; rfl

/--
@isnad1 id=le.1h5v.s10.0a55cbc3797a from=translated src=- shape=68bb6943 vocab=7bcfc3d8
-/
theorem norm_restrictionLinear_le (c : ℂ) {ρ σ : ℝ} (h : ρ ≤ σ)
    (f : C(Disk c σ, E)) : ‖restrictionLinear c h f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).2
  intro z
  exact f.norm_coe_le_norm _

def restrictionCLM (c : ℂ) {ρ σ : ℝ} (h : ρ ≤ σ) :
    C(Disk c σ, E) →L[ℂ] C(Disk c ρ, E) :=
  (restrictionLinear c h).mkContinuous 1 (by
    intro f
    simpa only [one_mul] using norm_restrictionLinear_le c h f)

/--
@isnad1 id=eq.1h6v.s10.4b5d42f54f00 from=translated src=- shape=5ec6ac97 vocab=0b4dc33b
-/
@[simp] theorem restrictionCLM_apply (c : ℂ) {ρ σ : ℝ} (h : ρ ≤ σ)
    (f : C(Disk c σ, E)) (z : Disk c ρ) :
    restrictionCLM c h f z = f ⟨z.1, closedBall_subset_closedBall h z.2⟩ := rfl

/--
@isnad1 id=eq.2h5v.s10.88c95b9fe9c3 from=translated src=- shape=bcdf444c vocab=5dff15ce
-/
theorem restrictionCLM_comp (c : ℂ) {r ρ σ : ℝ} (h₁ : r ≤ ρ) (h₂ : ρ ≤ σ) :
    (restrictionCLM (E := E) c h₁).comp (restrictionCLM c h₂) =
      restrictionCLM c (h₁.trans h₂) := by
  ext f z
  rfl

/--
@isnad1 id=ne.1h2v.s5.b315c38285dc from=translated src=- shape=dac64d00 vocab=f28ab30f
-/
theorem offset_ne_zero {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) : circleMap 0 δ θ ≠ 0 := by
  intro h
  have hn := congrArg norm h
  simp only [norm_circleMap_zero, abs_of_pos hδ, norm_zero] at hn
  exact hδ.ne' hn

/--
@isnad1 id=mem.1h5v.s6.386d7cdbad23 from=translated src=- shape=6f3c6785 vocab=ab07b6ea
-/
theorem translated_mem (c : ℂ) {ρ σ : ℝ} (hgap : ρ < σ)
    (z : Disk c ρ) (θ : ℝ) : z.1 + circleMap 0 (σ - ρ) θ ∈ closedBall c σ := by
  change dist (z.1 + circleMap 0 (σ - ρ) θ) c ≤ σ
  calc
    dist (z.1 + circleMap 0 (σ - ρ) θ) c ≤
      dist (z.1 + circleMap 0 (σ - ρ) θ) z.1 + dist z.1 c := dist_triangle _ _ _
    _ = ‖circleMap 0 (σ - ρ) θ‖ + dist z.1 c := by simp [dist_eq_norm]
    _ ≤ ‖circleMap 0 (σ - ρ) θ‖ + ρ := add_le_add_right z.2 _
    _ = σ := by rw [norm_circleMap_zero, abs_of_pos (sub_pos.mpr hgap)]; ring

def sample (c : ℂ) {ρ σ : ℝ} (hgap : ρ < σ) (θ : ℝ) :
    C(Disk c ρ, Disk c σ) where
  toFun z := ⟨z.1 + circleMap 0 (σ - ρ) θ, translated_mem c hgap z θ⟩
  continuous_toFun := (continuous_subtypeVal.add continuous_const).subtype_mk _

def weight (δ θ : ℝ) : ℂ := I / circleMap 0 δ θ

/--
@isnad1 id=eq.1h2v.s4.957327559933 from=translated src=- shape=eaa74477 vocab=2265833c
-/
theorem norm_weight {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) : ‖weight δ θ‖ = δ⁻¹ := by
  simp [weight, norm_circleMap_zero, abs_of_pos hδ, one_div]

def integrand (c : ℂ) {ρ σ : ℝ} (hgap : ρ < σ)
    (f : C(Disk c σ, E)) (θ : ℝ) : C(Disk c ρ, E) :=
  weight (σ - ρ) θ • f.comp (sample c hgap θ)

/--
@isnad1 id=le.1h6v.s8.56024c537fd6 from=translated src=- shape=24299324 vocab=8999b8c0
-/
theorem norm_integrand_le (c : ℂ) {ρ σ : ℝ} (hgap : ρ < σ)
    (f : C(Disk c σ, E)) (θ : ℝ) :
    ‖integrand c hgap f θ‖ ≤ (σ - ρ)⁻¹ * ‖f‖ := by
  have hδ : 0 < σ - ρ := sub_pos.mpr hgap
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro z
  change ‖weight (σ - ρ) θ • f (sample c hgap θ z)‖ ≤ _
  rw [norm_smul, norm_weight (sub_pos.mpr hgap)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (by positivity)

def cauchyMap (c : ℂ) {ρ σ : ℝ} (hgap : ρ < σ)
    (f : C(Disk c σ, E)) : C(Disk c ρ, E) :=
  (2 * Real.pi * I : ℂ)⁻¹ • ∫ θ : ℝ in (0)..(2 * Real.pi), integrand c hgap f θ

/--
@isnad1 id=eq.1h6v.s9.1ea3edeca155 from=translated src=- shape=71a11437 vocab=9e3a42b4
-/
theorem cauchyMap_smul (c : ℂ) {ρ σ : ℝ} (hgap : ρ < σ)
    (a : ℂ) (f : C(Disk c σ, E)) : cauchyMap c hgap (a • f) = a • cauchyMap c hgap f := by
  have heq : integrand c hgap (a • f) = fun θ => a • integrand c hgap f θ := by
    funext θ
    ext z
    exact smul_comm _ _ _
  rw [cauchyMap, heq, intervalIntegral.integral_smul, smul_comm]
  rfl

/--
@isnad1 id=le.1h5v.s8.f98fb075b0ab from=translated src=- shape=aef348e3 vocab=7a1f0358
-/
theorem norm_cauchyMap_le (c : ℂ) {ρ σ : ℝ} (hgap : ρ < σ)
    (f : C(Disk c σ, E)) : ‖cauchyMap c hgap f‖ ≤ (σ - ρ)⁻¹ * ‖f‖ := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 2 * Real.pi)
    (fun θ _ => norm_integrand_le c hgap f θ)
  have hnorm : ‖(2 * Real.pi * I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    simp [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [cauchyMap, norm_smul, hnorm]
  calc
    (2 * Real.pi)⁻¹ * ‖∫ θ : ℝ in (0)..(2 * Real.pi), integrand c hgap f θ‖ ≤
      (2 * Real.pi)⁻¹ * (((σ - ρ)⁻¹ * ‖f‖) * |2 * Real.pi - 0|) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
    _ = (σ - ρ)⁻¹ * ‖f‖ := by
      rw [sub_zero, abs_of_pos Real.two_pi_pos]
      field_simp

/--
@isnad1 id=le.1h4v.s9.b652c4fc63ed from=translated src=- shape=5a24536b vocab=2ffab219
-/
theorem norm_restrictionCLM_le (c : ℂ) {ρ σ : ℝ} (h : ρ ≤ σ) :
    ‖restrictionCLM (E := E) c h‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖restrictionLinear c h f‖ ≤ 1 * ‖f‖
  simpa only [one_mul] using norm_restrictionLinear_le c h f

variable [CompleteSpace E]

/--
@isnad1 id=le.0h4v.s6.796fbb834f93 from=translated src=- shape=6b70d39e vocab=52d5158e
-/
theorem ball_subset_outer (c : ℂ) {ρ σ : ℝ} (z : Disk c ρ) :
    ball (z : ℂ) (σ - ρ) ⊆ ball c σ := by
  intro w hw
  change dist w c < σ
  calc
    dist w c ≤ dist w (z : ℂ) + dist (z : ℂ) c := dist_triangle _ _ _
    _ < (σ - ρ) + ρ := add_lt_add_of_lt_of_le hw z.2
    _ = σ := by ring

omit [CompleteSpace E] in
/--
@isnad1 id=eq.1h5v.s8.1e170a842e35 from=translated src=- shape=710c1cc5 vocab=e15cf20c
-/
theorem circle_kernel_identity {δ : ℝ} (hδ : 0 < δ) (z : ℂ) (θ : ℝ) (v : E) :
    weight δ θ • v = deriv (circleMap z δ) θ •
      ((circleMap z δ θ - z) ^ (-2 : ℤ) • v) := by
  rw [deriv_circleMap, smul_smul]
  have hsub : circleMap z δ θ - z = circleMap 0 δ θ := by simp [circleMap]
  rw [hsub]
  congr 1
  rw [weight, zpow_neg, zpow_two]
  field_simp [offset_ne_zero hδ θ]

noncomputable def ofContinuousOn (c : ℂ) (r : ℝ) (F : ℂ → E)
    (hF : ContinuousOn F (closedBall c r)) : C(Disk c r, E) :=
  ⟨fun z => F z, hF.domRestrict⟩

omit [NormedSpace ℂ E] [CompleteSpace E] in
/--
@isnad1 id=eq.1h5v.s7.f8847b64039c from=translated src=- shape=f3a44992 vocab=ec0146f4
-/
@[simp] theorem ofContinuousOn_apply (c : ℂ) (r : ℝ) (F : ℂ → E)
    (hF : ContinuousOn F (closedBall c r)) (z : Disk c r) :
    ofContinuousOn c r F hF z = F z := rfl

end NavierStokes.CauchyRestriction
