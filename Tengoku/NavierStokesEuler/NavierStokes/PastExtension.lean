import Tengoku.NavierStokesEuler.NavierStokes.TimeLocalization
import Tengoku.NavierStokesEuler.NavierStokes.ResidualRegularity
import Tengoku.NavierStokesEuler.NavierStokes.SpacetimeEndpoint

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Extending activated physical fields to the whole open past

The physical hypotheses constrain only nonnegative times. We explicitly replace
negative-time values by zero. A zero germ at time zero makes this replacement
jointly smooth, without any assumption on the original negative-time values.
The actual residual is smooth and periodic on the whole open past and retains
the original residual's terminal germ and all of its terminal derivative data.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.PastExtension

open ProblemStatement TimeLocalization ResidualRegularity SmoothCutoffs

abbrev pastDomain : Set SpaceTime := SpacetimeEndpoint.openPast 1

section Generic

variable {V : Type*} [NormedAddCommGroup V]

/-- Preserve nonnegative times and replace all negative-time values by zero.-/
def zeroBefore (g : SpaceTime → V) (z : SpaceTime) : V :=
  if 0 ≤ z.1 then g z else 0

/--
@isnad1 id=eq.1h4v.s5.8d1f84b314ef from=translated src=- shape=1bff9eaa vocab=be1cc905
-/
theorem zeroBefore_of_nonneg (g : SpaceTime → V) {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    zeroBefore g (t, x) = g (t, x) := by
  simp only [zeroBefore, ht, ite_eq_left]

/--
@isnad1 id=eq.1h4v.s5.7aa2a3f9154e from=translated src=- shape=b352c6aa vocab=8fee58f6
-/
theorem zeroBefore_of_neg (g : SpaceTime → V) {t : ℝ} (ht : t < 0) (x : Space) :
    zeroBefore g (t, x) = 0 := by
  simp only [zeroBefore, not_le.mpr ht, ite_false]

/--
@isnad1 id=eqon.0h2v.s5.c539dca53390 from=translated src=- shape=85c73378 vocab=aa66ef7d
-/
theorem zeroBefore_eqOn_nonneg (g : SpaceTime → V) :
    EqOn (zeroBefore g) g (Ici (0 : ℝ) ×ˢ (univ : Set Space)) := by
  intro z hz
  exact zeroBefore_of_nonneg g hz.1 z.2

/--
@isnad1 id=eventual.1h3v.s6.477183903c44 from=translated src=- shape=f036bc90 vocab=4751e02f
-/
theorem zeroBefore_eventuallyEq_pos {g : SpaceTime → V} {z : SpaceTime}
    (hz : 0 < z.1) : zeroBefore g =ᶠ[𝓝 z] g := by
  have hU : {w : SpaceTime | 0 < w.1} ∈ 𝓝 z :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hz
  filter_upwards [hU] with w hw
  exact zeroBefore_of_nonneg g hw.le w.2

/--
@isnad1 id=eventual.1h3v.s6.7dbfeec24add from=translated src=- shape=062674de vocab=4751e02f
-/
theorem zeroBefore_eventually_zero_neg {g : SpaceTime → V} {z : SpaceTime}
    (hz : z.1 < 0) : zeroBefore g =ᶠ[𝓝 z] (fun _ => 0) := by
  have hU : {w : SpaceTime | w.1 < 0} ∈ 𝓝 z :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds hz
  filter_upwards [hU] with w hw
  exact zeroBefore_of_neg g hw w.2

/--
@isnad1 id=eventual.1h3v.s7.7497ac71403b from=translated src=- shape=55f60188 vocab=85a9f38a
-/
theorem zeroBefore_eventually_zero_at_zero {g : SpaceTime → V} (x : Space)
    (hzero : g =ᶠ[𝓝 (0, x)] (fun _ => 0)) :
    zeroBefore g =ᶠ[𝓝 (0, x)] (fun _ => 0) := by
  filter_upwards [hzero] with z hz
  by_cases ht : 0 ≤ z.1
  · simpa only [zeroBefore, ite_eq_left ht] using hz
  · simp only [zeroBefore, ite_eq_right ht]

/-- The zero germ also preserves every local derivative at time zero.
@isnad1 id=eventual.2h4v.s7.b46a45f6e6cf from=translated src=- shape=887f8aac vocab=f7c40b3e
-/
theorem zeroBefore_eventuallyEq_nonneg {g : SpaceTime → V}
    (hzero : ∀ x : Space, g =ᶠ[𝓝 (0, x)] (fun _ => 0))
    {t : ℝ} (ht : 0 ≤ t) (x : Space) : zeroBefore g =ᶠ[𝓝 (t, x)] g := by
  rcases lt_or_eq_of_le ht with hpos | heq
  · exact zeroBefore_eventuallyEq_pos hpos
  · subst t
    exact (zeroBefore_eventually_zero_at_zero x (hzero x)).trans (hzero x).symm

variable [NormedSpace ℝ V]

/-- Relative physical smoothness and a zero initial germ suffice for joint
smoothness on the entire open past. No negative-time regularity is assumed.
@isnad1 id=contdiff.2h2v.s9.1b84e151cbbc from=translated src=- shape=57e382b8 vocab=dbe3ce6c
-/
theorem zeroBefore_contDiffOn_past {g : SpaceTime → V}
    (hg : ContDiffOn ℝ ∞ g preSingularDomain)
    (hzero : ∀ x : Space, g =ᶠ[𝓝 (0, x)] (fun _ => 0)) :
    ContDiffOn ℝ ∞ (zeroBefore g) pastDomain := by
  rintro ⟨t, x⟩ hz
  rcases lt_trichotomy t 0 with hneg | heq | hpos
  · have hc : ContDiffAt ℝ ∞ (fun _ : SpaceTime => (0 : V)) (t, x) :=
      contDiffAt_const
    exact (hc.congr_of_eventuallyEq (zeroBefore_eventually_zero_neg hneg)).contDiffWithinAt
  · subst t
    have hc : ContDiffAt ℝ ∞ (fun _ : SpaceTime => (0 : V)) (0, x) :=
      contDiffAt_const
    exact (hc.congr_of_eventuallyEq
      (zeroBefore_eventually_zero_at_zero x (hzero x))).contDiffWithinAt
  · exact ((smooth_at_interior hg ⟨hpos, hz.1⟩ x).congr_of_eventuallyEq
      (zeroBefore_eventuallyEq_pos hpos)).contDiffWithinAt

omit [NormedSpace ℝ V] in
/--
@isnad1 id=unitspat.1h2v.s5.2c6c1e6248d9 from=translated src=- shape=9319c1d4 vocab=0c0200d0
-/
theorem zeroBefore_periodic {g : SpaceTime → V}
    (hg : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) g) :
    UnitSpatialPeriodsOn (Iio (1 : ℝ)) (zeroBefore g) := by
  intro t ht x i
  by_cases hnonneg : 0 ≤ t
  · rw [zeroBefore_of_nonneg g hnonneg, zeroBefore_of_nonneg g hnonneg]
    exact hg t ⟨hnonneg, ht⟩ x i
  · simp only [zeroBefore, ite_eq_right hnonneg]

end Generic

/-- Activated velocity with explicitly zero negative-time values.-/
def pastVelocity (u : VelocityField) : VelocityField := zeroBefore (activatedVelocity u)

/-- Activated pressure with explicitly zero negative-time values.-/
def pastPressure (p : PressureField) : PressureField := zeroBefore (activatedPressure p)

/--
@isnad1 id=eventual.0h2v.s7.4f2e526daa79 from=translated src=- shape=9de27a31 vocab=0f73547c
-/
theorem activatedVelocity_zero_germ (u : VelocityField) (x : Space) :
    activatedVelocity u =ᶠ[𝓝 (0, x)] (fun _ => 0) := by
  have hs : (fun z : SpaceTime => timeSwitch z.1) =ᶠ[𝓝 (0, x)] (fun _ => 0) :=
    timeSwitch_eventually_zero.comp_tendsto continuous_fst.continuousAt
  filter_upwards [hs] with z hz
  simp only [activatedVelocity, hz, zero_smul]

/--
@isnad1 id=eventual.0h2v.s6.a84c87b802d4 from=translated src=- shape=a90c6bac vocab=d9b2f5b8
-/
theorem activatedPressure_zero_germ (p : PressureField) (x : Space) :
    activatedPressure p =ᶠ[𝓝 (0, x)] (fun _ => 0) := by
  have hs : (fun z : SpaceTime => timeSwitch z.1) =ᶠ[𝓝 (0, x)] (fun _ => 0) :=
    timeSwitch_eventually_zero.comp_tendsto continuous_fst.continuousAt
  filter_upwards [hs] with z hz
  simp only [activatedPressure, hz, zero_mul]

/--
@isnad1 id=eq.1h3v.s5.275955159625 from=translated src=- shape=f813c4a3 vocab=615e2435
-/
theorem pastVelocity_eq_activated (u : VelocityField) {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    pastVelocity u (t, x) = activatedVelocity u (t, x) :=
  zeroBefore_of_nonneg _ ht x

/--
@isnad1 id=eq.1h3v.s5.409ee3260882 from=translated src=- shape=559b0456 vocab=d4c68adf
-/
theorem pastPressure_eq_activated (p : PressureField) {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    pastPressure p (t, x) = activatedPressure p (t, x) :=
  zeroBefore_of_nonneg _ ht x

/--
@isnad1 id=eq.1h3v.s6.6a0507533e4e from=translated src=- shape=5afb0380 vocab=40df0dce
-/
theorem pastVelocity_zero_negative (u : VelocityField) {t : ℝ} (ht : t < 0) (x : Space) :
    pastVelocity u (t, x) = 0 := zeroBefore_of_neg _ ht x

/--
@isnad1 id=eq.1h3v.s5.bde7f982a2be from=translated src=- shape=042203fa vocab=195cb852
-/
theorem pastPressure_zero_negative (p : PressureField) {t : ℝ} (ht : t < 0) (x : Space) :
    pastPressure p (t, x) = 0 := zeroBefore_of_neg _ ht x

/--
@isnad1 id=contdiff.1h1v.s9.a008e1af85a2 from=translated src=- shape=f8d5f15a vocab=429b2562
-/
theorem pastVelocity_smooth (u : VelocityField)
    (hu : ContDiffOn ℝ ∞ u preSingularDomain) :
    ContDiffOn ℝ ∞ (pastVelocity u) pastDomain :=
  zeroBefore_contDiffOn_past (activatedVelocity_smooth u hu) (activatedVelocity_zero_germ u)

/--
@isnad1 id=contdiff.1h1v.s8.1b392f9cb8f0 from=translated src=- shape=c9145e37 vocab=4f7548a7
-/
theorem pastPressure_smooth (p : PressureField)
    (hp : ContDiffOn ℝ ∞ p preSingularDomain) :
    ContDiffOn ℝ ∞ (pastPressure p) pastDomain :=
  zeroBefore_contDiffOn_past (activatedPressure_smooth p hp) (activatedPressure_zero_germ p)

/--
@isnad1 id=unitspat.1h1v.s5.708deadd9123 from=translated src=- shape=0049d6fe vocab=5419bb8f
-/
theorem pastVelocity_periodic (u : VelocityField)
    (hu : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) u) :
    UnitSpatialPeriodsOn (Iio (1 : ℝ)) (pastVelocity u) :=
  zeroBefore_periodic (activatedVelocity_periodic u _ hu)

/--
@isnad1 id=unitspat.1h1v.s5.b1531ca4d9e1 from=translated src=- shape=c2a6da8c vocab=02e50104
-/
theorem pastPressure_periodic (p : PressureField)
    (hp : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) p) :
    UnitSpatialPeriodsOn (Iio (1 : ℝ)) (pastPressure p) :=
  zeroBefore_periodic (activatedPressure_periodic p _ hp)

/--
@isnad1 id=eventual.1h3v.s6.fbfcda202032 from=translated src=- shape=79738ce0 vocab=91104558
-/
theorem pastVelocity_eventuallyEq_activated (u : VelocityField) {t : ℝ}
    (ht : 0 ≤ t) (x : Space) :
    pastVelocity u =ᶠ[𝓝 (t, x)] activatedVelocity u :=
  zeroBefore_eventuallyEq_nonneg (activatedVelocity_zero_germ u) ht x

/--
@isnad1 id=eventual.1h3v.s6.636561dd098c from=translated src=- shape=77cd65cb vocab=55873560
-/
theorem pastPressure_eventuallyEq_activated (p : PressureField) {t : ℝ}
    (ht : 0 ≤ t) (x : Space) :
    pastPressure p =ᶠ[𝓝 (t, x)] activatedPressure p :=
  zeroBefore_eventuallyEq_nonneg (activatedPressure_zero_germ p) ht x

/--
@isnad1 id=eq.1h3v.s5.54fd4d0d11f7 from=translated src=- shape=25f6870b vocab=07be0a4d
-/
theorem pastVelocity_eq_late (u : VelocityField) {t : ℝ} (ht : 3 / 4 ≤ t) (x : Space) :
    pastVelocity u (t, x) = u (t, x) := by
  rw [pastVelocity_eq_activated u (by linarith), activatedVelocity_eq_late u ht]

/--
@isnad1 id=eq.1h3v.s5.199c9b8629ac from=translated src=- shape=7f2bca09 vocab=d8fa47b6
-/
theorem pastPressure_eq_late (p : PressureField) {t : ℝ} (ht : 3 / 4 ≤ t) (x : Space) :
    pastPressure p (t, x) = p (t, x) := by
  rw [pastPressure_eq_activated p (by linarith), activatedPressure_eq_late p ht]

/--
@isnad1 id=eventual.1h3v.s6.041ff9ff1446 from=translated src=- shape=a93b557a vocab=300c95c1
-/
theorem pastVelocity_eventuallyEq_late (u : VelocityField) {t : ℝ}
    (ht : 3 / 4 < t) (x : Space) : pastVelocity u =ᶠ[𝓝 (t, x)] u :=
  (pastVelocity_eventuallyEq_activated u (by linarith) x).trans
    (activatedVelocity_eventuallyEq_late u ht x)

/--
@isnad1 id=eventual.1h3v.s6.5dc121f46b91 from=translated src=- shape=f3c40668 vocab=1618b9d2
-/
theorem pastPressure_eventuallyEq_late (p : PressureField) {t : ℝ}
    (ht : 3 / 4 < t) (x : Space) : pastPressure p =ᶠ[𝓝 (t, x)] p :=
  (pastPressure_eventuallyEq_activated p (by linarith) x).trans
    (activatedPressure_eventuallyEq_late p ht x)

/--
@isnad1 id=eq.3h3v.s8.3c4c669dd40a from=translated src=- shape=552c43fe vocab=07af5f09
-/
theorem pastVelocity_divergence_free (u : VelocityField)
    (hu : ContDiffOn ℝ ∞ u preSingularDomain)
    (hdiv : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : Space, spatialDivergence u t x = 0) :
    ∀ t ∈ Iio (1 : ℝ), ∀ x : Space, spatialDivergence (pastVelocity u) t x = 0 := by
  intro t ht x
  by_cases hnonneg : 0 ≤ t
  · have hder := spatialDerivative_congr (pastVelocity_eventuallyEq_activated u hnonneg x)
    simpa only [spatialDivergence, hder] using
      activatedVelocity_divergence_free u hu hdiv t ⟨hnonneg, ht⟩ x
  · have heq : pastVelocity u =ᶠ[𝓝 (t, x)] (fun _ => 0) :=
      zeroBefore_eventually_zero_neg (lt_of_not_ge hnonneg)
    have hder := spatialDerivative_congr heq
    simp only [spatialDivergence, hder]
    simp [spatialDerivative]

/--
@isnad1 id=speedunb.1h1v.s3.04d2a4e96117 from=translated src=- shape=2c86d966 vocab=007c7690
-/
theorem pastVelocity_speed_unbounded (u : VelocityField) (hu : SpeedUnboundedAtOne u) :
    SpeedUnboundedAtOne (pastVelocity u) := by
  intro M hM δ hδ
  obtain ⟨t, x, ht, hnear, hlarge⟩ := activatedVelocity_speed_unbounded u hu M hM δ hδ
  refine ⟨t, x, ht, hnear, ?_⟩
  simpa only [pastVelocity_eq_activated u ht.1.le] using hlarge

/-- The force used by the endpoint theorem is the actual residual of the
new fields on the entire open past, including negative times.-/
def pastResidual (u : VelocityField) (p : PressureField) : VelocityField :=
  fun z => navierStokesResidual (pastVelocity u) (pastPressure p) z.1 z.2

/--
@isnad1 id=contdiff.2h2v.s9.6ae8581fe636 from=translated src=- shape=df691a7a vocab=8e1c040f
-/
theorem pastResidual_smooth (u : VelocityField) (p : PressureField)
    (hu : ContDiffOn ℝ ∞ u preSingularDomain)
    (hp : ContDiffOn ℝ ∞ p preSingularDomain) :
    ContDiffOn ℝ ∞ (pastResidual u p) pastDomain :=
  contDiffOn_residual (SpacetimeEndpoint.openPast_isOpen 1)
    (pastVelocity_smooth u hu) (pastPressure_smooth p hp)

/--
@isnad1 id=unitspat.2h2v.s5.602e4c1d70f8 from=translated src=- shape=5aea2083 vocab=5f95c87e
-/
theorem pastResidual_periodic (u : VelocityField) (p : PressureField)
    (hu : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) u)
    (hp : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) p) :
    UnitSpatialPeriodsOn (Iio (1 : ℝ)) (pastResidual u p) :=
  residual_periods isOpen_Iio (pastVelocity_periodic u hu) (pastPressure_periodic p hp)

/--
@isnad1 id=eventual.1h4v.s7.2f68655b9a02 from=translated src=- shape=349dceb1 vocab=42d387ff
-/
theorem pastResidual_eventually_zero_nonpos (u : VelocityField) (p : PressureField)
    {t : ℝ} (ht : t ≤ 0) (x : Space) :
    pastResidual u p =ᶠ[𝓝 (t, x)] (fun _ => 0) := by
  rcases lt_or_eq_of_le ht with hneg | heq
  · exact residual_eventually_zero
      (zeroBefore_eventually_zero_neg hneg) (zeroBefore_eventually_zero_neg hneg)
  · subst t
    exact residual_eventually_zero
      (zeroBefore_eventually_zero_at_zero x (activatedVelocity_zero_germ u x))
      (zeroBefore_eventually_zero_at_zero x (activatedPressure_zero_germ p x))

/--
@isnad1 id=eq.1h4v.s6.8fb11af111fe from=translated src=- shape=a36f499c vocab=1851fe11
-/
theorem pastResidual_zero_nonpos (u : VelocityField) (p : PressureField)
    {t : ℝ} (ht : t ≤ 0) (x : Space) : pastResidual u p (t, x) = 0 :=
  (pastResidual_eventually_zero_nonpos u p ht x).self_of_nhds

/--
@isnad1 id=eq.1h4v.s5.9379cbaac902 from=translated src=- shape=7450d78c vocab=8c1f61ae
-/
theorem pastResidual_eq_activated (u : VelocityField) (p : PressureField)
    {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    pastResidual u p (t, x) =
      navierStokesResidual (activatedVelocity u) (activatedPressure p) t x :=
  residual_congr (pastVelocity_eventuallyEq_activated u ht x)
    (pastPressure_eventuallyEq_activated p ht x)

/--
@isnad1 id=eventual.1h4v.s6.20af3d41fbe3 from=translated src=- shape=908d5236 vocab=d9141f70
-/
theorem pastResidual_eventuallyEq_late (u : VelocityField) (p : PressureField)
    {t : ℝ} (ht : 3 / 4 < t) (x : Space) :
    pastResidual u p =ᶠ[𝓝 (t, x)] (fun z => navierStokesResidual u p z.1 z.2) :=
  residual_eventuallyEq (pastVelocity_eventuallyEq_late u ht x)
    (pastPressure_eventuallyEq_late p ht x)

/--
@isnad1 id=eq.1h4v.s5.7a9b8516e381 from=translated src=- shape=37e1e0d4 vocab=1ebb2b45
-/
theorem pastResidual_eq_late (u : VelocityField) (p : PressureField)
    {t : ℝ} (ht : 3 / 4 < t) (x : Space) :
    pastResidual u p (t, x) = navierStokesResidual u p t x :=
  (pastResidual_eventuallyEq_late u p ht x).self_of_nhds

/-- Full joint derivative tensors, not only values, retain the terminal germ.
@isnad1 id=eq.1h5v.s10.e013a89a7397 from=translated src=- shape=8dcd4d44 vocab=589c1116
-/
theorem pastResidual_iteratedFDeriv_eq_late (u : VelocityField) (p : PressureField)
    (n : ℕ) {t : ℝ} (ht : 3 / 4 < t) (x : Space) :
    iteratedFDeriv ℝ n (pastResidual u p) (t, x) =
      iteratedFDeriv ℝ n (fun z => navierStokesResidual u p z.1 z.2) (t, x) := by
  have heq := pastResidual_eventuallyEq_late u p ht x
  have heq' : pastResidual u p =ᶠ[𝓝[univ] (t, x)]
      (fun z => navierStokesResidual u p z.1 z.2) := heq.filter_mono nhdsWithin_le_nhds
  simpa only [iteratedFDerivWithin_univ] using
    heq'.iteratedFDerivWithin_eq (𝕜 := ℝ) heq.eq_of_nhds n

/-- Any locally uniform limiting full derivative tensor transfers unchanged.
This hypothesis is not supplied by the zero extension itself.
@isnad1 id=tendstol.1h4v.s11.7399b7637f7c from=translated src=- shape=6a99c447 vocab=eb9382c4
-/
theorem pastResidual_locallyUniform_limit (u : VelocityField) (p : PressureField)
    (n : ℕ) (L : Space → SpaceTime[×n]→L[ℝ] Space)
    (hlim : TendstoLocallyUniformly
      (fun t x => iteratedFDeriv ℝ n (fun z => navierStokesResidual u p z.1 z.2) (t, x))
      L (𝓝[<] (1 : ℝ))) :
    TendstoLocallyUniformly (fun t x => iteratedFDeriv ℝ n (pastResidual u p) (t, x))
      L (𝓝[<] (1 : ℝ)) := by
  intro U hU x
  obtain ⟨s, hs, hbound⟩ := hlim U hU x
  refine ⟨s, hs, ?_⟩
  have hlate₀ : ∀ᶠ t in 𝓝 (1 : ℝ), 3 / 4 < t :=
    Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)
  have hlate : ∀ᶠ t in 𝓝[<] (1 : ℝ), 3 / 4 < t :=
    hlate₀.filter_mono nhdsWithin_le_nhds
  filter_upwards [hbound, hlate] with t ht htlate y hy
  rw [pastResidual_iteratedFDeriv_eq_late u p n htlate y]
  exact ht y hy

/-- The full derivative family required by `SpacetimeEndpoint` is supplied
by the actual derivatives of the constructed past residual.
@isnad1 id=hasfderi.3h4v.s12.0033858bdb29 from=translated src=- shape=34e62902 vocab=e9b60677
-/
theorem pastResidual_derivative_recurrence (u : VelocityField) (p : PressureField)
    (hu : ContDiffOn ℝ ∞ u preSingularDomain)
    (hp : ContDiffOn ℝ ∞ p preSingularDomain) (n : ℕ) (z : SpaceTime)
    (hz : z.1 < 1) :
    HasFDerivAt (iteratedFDeriv ℝ n (pastResidual u p))
      (iteratedFDeriv ℝ (n + 1) (pastResidual u p) z).curryLeft z := by
  have hs : ContDiffAt ℝ ∞ (pastResidual u p) z :=
    (pastResidual_smooth u p hu hp).contDiffAt
      ((SpacetimeEndpoint.openPast_isOpen 1).mem_nhds ⟨hz, mem_univ z.2⟩)
  have hi : ContDiffAt ℝ 1 (iteratedFDeriv ℝ n (pastResidual u p)) z :=
    hs.iteratedFDeriv_right (by exact_mod_cast (le_top : 1 + (n : ℕ∞) ≤ ⊤))
  have hd := (hi.differentiableAt (by simp)).hasFDerivAt
  simp only [fderiv_iteratedFDeriv, Function.comp_apply] at hd
  exact hd

/-- A direct adapter to joint endpoint regularity. Only the locally uniform
limits near time one remain an analytic input; no negative-time assumptions
are imposed on the original velocity or pressure.
@isnad1 id=ex.3h3v.s11.dad497db92ed from=translated src=- shape=56da6386 vocab=b48f6df9
-/
theorem exists_joint_endpoint_extension_of_residual_limits
    (u : VelocityField) (p : PressureField)
    (hu : ContDiffOn ℝ ∞ u preSingularDomain)
    (hp : ContDiffOn ℝ ∞ p preSingularDomain)
    (L : Space → FormalMultilinearSeries ℝ SpaceTime Space)
    (hlim : ∀ n : ℕ, TendstoLocallyUniformly
      (fun t x => iteratedFDeriv ℝ n (fun z => navierStokesResidual u p z.1 z.2) (t, x))
      (fun x => L x n) (𝓝[<] (1 : ℝ))) :
    ∃ g : VelocityField, EqOn g (pastResidual u p) pastDomain ∧
      ContDiffOn ℝ ∞ g (SpacetimeEndpoint.closedPast 1) ∧
      ∀ n : ℕ, ∀ x : Space,
        iteratedFDerivWithin ℝ n g (SpacetimeEndpoint.closedPast 1) (1, x) = L x n := by
  apply SpacetimeEndpoint.exists_joint_endpoint_extension
    (J := ftaylorSeries ℝ (pastResidual u p))
  · intro z _
    rfl
  · exact pastResidual_derivative_recurrence u p hu hp
  · intro n
    exact pastResidual_locallyUniform_limit u p n (fun x => L x n) (hlim n)

end NavierStokes.PastExtension
