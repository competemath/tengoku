import Tengoku.NavierStokesEuler.NavierStokes.ProblemStatement
import Tengoku.Seed.Analysis.Calculus.ContDiff.Operations
import Tengoku.Seed.Analysis.Calculus.FDeriv.Add

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Regularity and locality of the concrete Navier--Stokes residual

All operators below are the ordinary derivatives in `ProblemStatement`.
The main regularity theorem is on an open spacetime domain; it does not
differentiate an unspecified extension through a time boundary.
-/

namespace NavierStokes.ResidualRegularity

noncomputable section

open ProblemStatement Set Filter
open scoped BigOperators ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Parameter-dependent spatial differentiation lowers regularity by one.
The output is the actual Fréchet derivative of each spatial slice.
@isnad1 id=contdiff.3h5v.s10.7ef7c96eaa45 from=translated src=- shape=f3898723 vocab=59ba2f0a
-/
theorem contDiffOn_space_fderiv {s : Set SpaceTime} {g : SpaceTime → V}
    {m n : WithTop ℕ∞} (hs : IsOpen s) (hg : ContDiffOn ℝ n g s)
    (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (fun z => fderiv ℝ (fun y : Space => g (z.1, y)) z.2) s := by
  intro z hz
  have hpair : ContDiffAt ℝ n
      (Function.uncurry (fun w : SpaceTime => fun y : Space => g (w.1, y)))
      (z, z.2) :=
    (hg.contDiffAt (hs.mem_nhds hz)).comp (z, z.2)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (hpair.fderiv contDiffAt_snd hmn).contDiffWithinAt

/-- Parameter-dependent time differentiation lowers regularity by one.
@isnad1 id=contdiff.3h5v.s9.7ae302792c91 from=translated src=- shape=dc506a23 vocab=59ba2f0a
-/
theorem contDiffOn_time_fderiv {s : Set SpaceTime} {g : SpaceTime → V}
    {m n : WithTop ℕ∞} (hs : IsOpen s) (hg : ContDiffOn ℝ n g s)
    (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (fun z => fderiv ℝ (fun t : ℝ => g (t, z.2)) z.1) s := by
  intro z hz
  have hpair : ContDiffAt ℝ n
      (Function.uncurry (fun w : SpaceTime => fun t : ℝ => g (t, w.2)))
      (z, z.1) :=
    (hg.contDiffAt (hs.mem_nhds hz)).comp (z, z.1)
      (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  exact (hpair.fderiv contDiffAt_fst hmn).contDiffWithinAt

/--
@isnad1 id=contdiff.2h2v.s9.8c109b66bb97 from=translated src=- shape=7a54cec7 vocab=81e2d304
-/
theorem contDiffOn_temporalDerivative {s : Set SpaceTime} {u : VelocityField}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) :
    ContDiffOn ℝ ∞ (fun z => temporalDerivative u z.1 z.2) s :=
  (contDiffOn_time_fderiv hs hu (by simp)).clm_apply contDiffOn_const

/--
@isnad1 id=contdiff.2h2v.s10.79a30bb44593 from=translated src=- shape=9308413e vocab=db6f454b
-/
theorem contDiffOn_spatialDerivative {s : Set SpaceTime} {u : VelocityField}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) :
    ContDiffOn ℝ ∞ (fun z => spatialDerivative u z.1 z.2) s :=
  contDiffOn_space_fderiv hs hu (by simp)

/--
@isnad1 id=contdiff.2h2v.s9.b60114882b6b from=translated src=- shape=7a54cec7 vocab=d821faea
-/
theorem contDiffOn_advection {s : Set SpaceTime} {u : VelocityField}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) :
    ContDiffOn ℝ ∞ (fun z => advection u z.1 z.2) s :=
  (contDiffOn_spatialDerivative hs hu).clm_apply hu

/--
@isnad1 id=contdiff.2h2v.s9.ab7abd6488a2 from=translated src=- shape=f0405dd7 vocab=7af2029b
-/
theorem contDiffOn_pressureGradient {s : Set SpaceTime} {p : PressureField}
    (hs : IsOpen s) (hp : ContDiffOn ℝ ∞ p s) :
    ContDiffOn ℝ ∞ (fun z => pressureGradient p z.1 z.2) s := by
  unfold pressureGradient
  apply ContDiffOn.sum
  intro i _
  exact ((contDiffOn_space_fderiv hs hp (by simp)).clm_apply contDiffOn_const).smul
    contDiffOn_const

/--
@isnad1 id=contdiff.2h2v.s9.8f945a6fc2ee from=translated src=- shape=7a54cec7 vocab=a8e957d7
-/
theorem contDiffOn_spatialLaplacian {s : Set SpaceTime} {u : VelocityField}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) :
    ContDiffOn ℝ ∞ (fun z => spatialLaplacian u z.1 z.2) s := by
  unfold spatialLaplacian
  apply ContDiffOn.sum
  intro i _
  have hdir : ContDiffOn ℝ ∞
      (fun z => spatialDerivative u z.1 z.2 (coordinateVector i)) s :=
    (contDiffOn_spatialDerivative hs hu).clm_apply contDiffOn_const
  exact (contDiffOn_space_fderiv hs hdir (by simp)).clm_apply contDiffOn_const

/-- Jointly smooth velocity and pressure have a jointly smooth actual residual.
@isnad1 id=contdiff.3h3v.s9.ec609ba6bb88 from=translated src=- shape=e2925692 vocab=f6facb21
-/
theorem contDiffOn_residual {s : Set SpaceTime} {u : VelocityField} {p : PressureField}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) (hp : ContDiffOn ℝ ∞ p s) :
    ContDiffOn ℝ ∞ (fun z => navierStokesResidual u p z.1 z.2) s :=
  (((contDiffOn_temporalDerivative hs hu).add (contDiffOn_advection hs hu)).sub
    (contDiffOn_spatialLaplacian hs hu)).add (contDiffOn_pressureGradient hs hp)

/--
@isnad1 id=contdiff.3h3v.s9.01089b0d7782 from=translated src=- shape=21a9d884 vocab=1b2bdf3a
-/
theorem contDiffOn_residual_product {times : Set ℝ} {u : VelocityField} {p : PressureField}
    (ht : IsOpen times) (hu : ContDiffOn ℝ ∞ u (times ×ˢ (univ : Set Space)))
    (hp : ContDiffOn ℝ ∞ p (times ×ˢ (univ : Set Space))) :
    ContDiffOn ℝ ∞ (fun z => navierStokesResidual u p z.1 z.2)
      (times ×ˢ (univ : Set Space)) :=
  contDiffOn_residual (ht.prod isOpen_univ) hu hp

/-- The candidate's relative smoothness hypotheses suffice at all interior times.
@isnad1 id=contdiff.2h2v.s9.49cbba1fec03 from=translated src=- shape=e6962582 vocab=aea00bbd
-/
theorem contDiffOn_residual_interior {u : VelocityField} {p : PressureField}
    (hu : ContDiffOn ℝ ∞ u preSingularDomain)
    (hp : ContDiffOn ℝ ∞ p preSingularDomain) :
    ContDiffOn ℝ ∞ (fun z => navierStokesResidual u p z.1 z.2)
      (Ioo (0 : ℝ) 1 ×ˢ (univ : Set Space)) := by
  have hsub : Ioo (0 : ℝ) 1 ×ˢ (univ : Set Space) ⊆ preSingularDomain := by
    intro z hz
    exact ⟨⟨hz.1.1.le, hz.1.2⟩, hz.2⟩
  exact contDiffOn_residual_product isOpen_Ioo (hu.mono hsub) (hp.mono hsub)

/-! ## Exact spatial periods -/

/-- A spatial unit period passes to the actual derivative of the spatial
slice. No differentiability hypothesis is needed for this translation rule.
@isnad1 id=unitspat.1h3v.s9.cc34fdb90fe2 from=translated src=- shape=110001c0 vocab=0eeb3b2b
-/
theorem space_fderiv_periods {g : SpaceTime → V} {times : Set ℝ}
    (hg : UnitSpatialPeriodsOn times g) :
    UnitSpatialPeriodsOn times
      (fun z => fderiv ℝ (fun y : Space => g (z.1, y)) z.2) := by
  intro t ht x i
  have heq : (fun y : Space => g (t, y + coordinateVector i)) =
      (fun y : Space => g (t, y)) := by
    funext y
    exact hg t ht y i
  have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := fun y : Space => g (t, y))
    (x := x) (coordinateVector i)
  rw [heq] at hd
  exact hd.symm

/-- Time differentiation preserves spatial periods when the period identity
holds on an open neighborhood of the time being differentiated.
@isnad1 id=unitspat.2h2v.s5.ad5d87d0eefd from=translated src=- shape=d5ef9b57 vocab=cf7f0bc5
-/
theorem temporalDerivative_periods {u : VelocityField} {times : Set ℝ}
    (htimes : IsOpen times) (hu : UnitSpatialPeriodsOn times u) :
    UnitSpatialPeriodsOn times (fun z => temporalDerivative u z.1 z.2) := by
  intro t ht x i
  have heq : (fun r : ℝ => u (r, x + coordinateVector i)) =ᶠ[𝓝 t]
      (fun r : ℝ => u (r, x)) := by
    filter_upwards [htimes.mem_nhds ht] with r hr
    exact hu r hr x i
  exact congrArg (fun L : ℝ →L[ℝ] Space => L 1) heq.fderiv_eq

/--
@isnad1 id=unitspat.1h2v.s8.c1dbe4cca5f7 from=translated src=- shape=9bd5ea46 vocab=c21edf5d
-/
theorem spatialDerivative_periods {u : VelocityField} {times : Set ℝ}
    (hu : UnitSpatialPeriodsOn times u) :
    UnitSpatialPeriodsOn times (fun z => spatialDerivative u z.1 z.2) :=
  space_fderiv_periods hu

/--
@isnad1 id=unitspat.1h2v.s4.e4299fc4a63a from=translated src=- shape=168e21fb vocab=7dc2042a
-/
theorem advection_periods {u : VelocityField} {times : Set ℝ}
    (hu : UnitSpatialPeriodsOn times u) :
    UnitSpatialPeriodsOn times (fun z => advection u z.1 z.2) := by
  intro t ht x i
  exact congrArg₂ (fun (L : Space →L[ℝ] Space) (v : Space) => L v)
    (spatialDerivative_periods hu t ht x i) (hu t ht x i)

/--
@isnad1 id=unitspat.1h2v.s4.5236c613adc5 from=translated src=- shape=fd3d4df4 vocab=67d6a93d
-/
theorem pressureGradient_periods {p : PressureField} {times : Set ℝ}
    (hp : UnitSpatialPeriodsOn times p) :
    UnitSpatialPeriodsOn times (fun z => pressureGradient p z.1 z.2) := by
  intro t ht x i
  exact congrArg (fun L : Space →L[ℝ] ℝ =>
    ∑ j : Fin 3, (L (coordinateVector j)) • coordinateVector j)
    (space_fderiv_periods hp t ht x i)

/--
@isnad1 id=unitspat.1h2v.s4.9863daaa147d from=translated src=- shape=168e21fb vocab=616a1c6e
-/
theorem spatialLaplacian_periods {u : VelocityField} {times : Set ℝ}
    (hu : UnitSpatialPeriodsOn times u) :
    UnitSpatialPeriodsOn times (fun z => spatialLaplacian u z.1 z.2) := by
  intro t ht x i
  unfold spatialLaplacian
  apply Finset.sum_congr rfl
  intro j _
  have hdir : UnitSpatialPeriodsOn times
      (fun z => spatialDerivative u z.1 z.2 (coordinateVector j)) := by
    intro r hr y k
    exact congrArg (fun L : Space →L[ℝ] Space => L (coordinateVector j))
      (spatialDerivative_periods hu r hr y k)
  exact congrArg (fun L : Space →L[ℝ] Space => L (coordinateVector j))
    (space_fderiv_periods hdir t ht x i)

/-- The concrete residual has the same unit spatial periods as its inputs.
Openness is needed only to pass the period identity through time differentiation.
@isnad1 id=unitspat.3h3v.s5.296ed0d6a666 from=translated src=- shape=ca990890 vocab=55899397
-/
theorem residual_periods {u : VelocityField} {p : PressureField} {times : Set ℝ}
    (htimes : IsOpen times) (hu : UnitSpatialPeriodsOn times u)
    (hp : UnitSpatialPeriodsOn times p) :
    UnitSpatialPeriodsOn times (fun z => navierStokesResidual u p z.1 z.2) := by
  intro t ht x i
  have htime := temporalDerivative_periods htimes hu t ht x i
  have hadv := advection_periods hu t ht x i
  have hlap := spatialLaplacian_periods hu t ht x i
  have hgrad := pressureGradient_periods hp t ht x i
  unfold navierStokesResidual
  dsimp only at htime hadv hlap hgrad ⊢
  rw [htime, hadv, hlap, hgrad]

/--
@isnad1 id=unitspat.2h2v.s6.a11a1b5dec56 from=translated src=- shape=c23a590a vocab=8255f373
-/
theorem residual_periods_interior {u : VelocityField} {p : PressureField}
    (hu : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) u)
    (hp : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) p) :
    UnitSpatialPeriodsOn (Ioo (0 : ℝ) 1)
      (fun z => navierStokesResidual u p z.1 z.2) := by
  apply residual_periods isOpen_Ioo
  · intro t ht x i
    exact hu t ⟨ht.1.le, ht.2⟩ x i
  · intro t ht x i
    exact hp t ⟨ht.1.le, ht.2⟩ x i

/-! ## Locality, without differentiability assumptions -/

/--
@isnad1 id=eq.1h4v.s9.23bd3f2dd2c7 from=translated src=- shape=6afbb3d3 vocab=cd4125ed
-/
theorem space_fderiv_congr {f g : SpaceTime → V} {z : SpaceTime}
    (h : f =ᶠ[𝓝 z] g) :
    fderiv ℝ (fun y : Space => f (z.1, y)) z.2 =
      fderiv ℝ (fun y : Space => g (z.1, y)) z.2 := by
  have hslice : (fun y : Space => f (z.1, y)) =ᶠ[𝓝 z.2]
      (fun y : Space => g (z.1, y)) :=
    h.comp_tendsto (continuousAt_const.prodMk continuousAt_id)
  exact hslice.fderiv_eq

/--
@isnad1 id=eq.1h4v.s8.637ebc866988 from=translated src=- shape=ea8eb1be vocab=cd4125ed
-/
theorem time_fderiv_congr {f g : SpaceTime → V} {z : SpaceTime}
    (h : f =ᶠ[𝓝 z] g) :
    fderiv ℝ (fun t : ℝ => f (t, z.2)) z.1 =
      fderiv ℝ (fun t : ℝ => g (t, z.2)) z.1 := by
  have hslice : (fun t : ℝ => f (t, z.2)) =ᶠ[𝓝 z.1]
      (fun t : ℝ => g (t, z.2)) :=
    h.comp_tendsto (continuousAt_id.prodMk continuousAt_const)
  exact hslice.fderiv_eq

/--
@isnad1 id=eq.1h3v.s6.c0a088fdb81d from=translated src=- shape=92f68102 vocab=41b94c63
-/
theorem temporalDerivative_congr {u v : VelocityField} {z : SpaceTime}
    (h : u =ᶠ[𝓝 z] v) :
    temporalDerivative u z.1 z.2 = temporalDerivative v z.1 z.2 := by
  unfold temporalDerivative
  rw [time_fderiv_congr h]

/--
@isnad1 id=eq.1h3v.s8.dff9f4acfcc3 from=translated src=- shape=7e942b52 vocab=ba5377ed
-/
theorem spatialDerivative_congr {u v : VelocityField} {z : SpaceTime}
    (h : u =ᶠ[𝓝 z] v) :
    spatialDerivative u z.1 z.2 = spatialDerivative v z.1 z.2 :=
  space_fderiv_congr h

/--
@isnad1 id=eq.1h3v.s6.959bcf24dab8 from=translated src=- shape=92f68102 vocab=6d682f50
-/
theorem advection_congr {u v : VelocityField} {z : SpaceTime}
    (h : u =ᶠ[𝓝 z] v) : advection u z.1 z.2 = advection v z.1 z.2 := by
  unfold advection
  rw [spatialDerivative_congr h]
  exact congrArg (spatialDerivative v z.1 z.2) h.self_of_nhds

/--
@isnad1 id=eq.1h3v.s6.dc3df010447b from=translated src=- shape=00408c11 vocab=ae586698
-/
theorem pressureGradient_congr {p q : PressureField} {z : SpaceTime}
    (h : p =ᶠ[𝓝 z] q) : pressureGradient p z.1 z.2 = pressureGradient q z.1 z.2 := by
  unfold pressureGradient
  rw [space_fderiv_congr h]

/--
@isnad1 id=eq.1h3v.s6.bcefb6a969f3 from=translated src=- shape=92f68102 vocab=61acf48e
-/
theorem spatialLaplacian_congr {u v : VelocityField} {z : SpaceTime}
    (h : u =ᶠ[𝓝 z] v) : spatialLaplacian u z.1 z.2 = spatialLaplacian v z.1 z.2 := by
  unfold spatialLaplacian
  apply Finset.sum_congr rfl
  intro i _
  have hdir : (fun w => spatialDerivative u w.1 w.2 (coordinateVector i)) =ᶠ[𝓝 z]
      (fun w => spatialDerivative v w.1 w.2 (coordinateVector i)) := by
    filter_upwards [h.eventuallyEq_nhds] with w hw
    rw [spatialDerivative_congr hw]
  exact congrArg (fun L : Space →L[ℝ] Space => L (coordinateVector i))
    (space_fderiv_congr hdir)

/-- Local agreement of the two inputs implies agreement of their concrete
residual at the point, including the iterated spatial derivative.
@isnad1 id=eq.2h5v.s7.2e357c071702 from=translated src=- shape=6d31c117 vocab=d4550cd7
-/
theorem residual_congr {u v : VelocityField} {p q : PressureField} {z : SpaceTime}
    (hu : u =ᶠ[𝓝 z] v) (hp : p =ᶠ[𝓝 z] q) :
    navierStokesResidual u p z.1 z.2 = navierStokesResidual v q z.1 z.2 := by
  unfold navierStokesResidual
  rw [temporalDerivative_congr hu, advection_congr hu,
    spatialLaplacian_congr hu, pressureGradient_congr hp]

/--
@isnad1 id=eventual.2h5v.s7.2af7cee8bdd5 from=translated src=- shape=7d6108ca vocab=d4550cd7
-/
theorem residual_eventuallyEq {u v : VelocityField} {p q : PressureField} {z : SpaceTime}
    (hu : u =ᶠ[𝓝 z] v) (hp : p =ᶠ[𝓝 z] q) :
    (fun w => navierStokesResidual u p w.1 w.2) =ᶠ[𝓝 z]
      (fun w => navierStokesResidual v q w.1 w.2) := by
  filter_upwards [hu.eventuallyEq_nhds, hp.eventuallyEq_nhds] with w huw hpw
  exact residual_congr huw hpw

/--
@isnad1 id=eqon.3h5v.s6.5d34c164f16d from=translated src=- shape=b036a989 vocab=dcec33cb
-/
theorem residual_eqOn {u v : VelocityField} {p q : PressureField} {s : Set SpaceTime}
    (hs : IsOpen s) (hu : EqOn u v s) (hp : EqOn p q s) :
    EqOn (fun z => navierStokesResidual u p z.1 z.2)
      (fun z => navierStokesResidual v q z.1 z.2) s := by
  intro z hz
  apply residual_congr
  · filter_upwards [hs.mem_nhds hz] with w hw
    exact hu hw
  · filter_upwards [hs.mem_nhds hz] with w hw
    exact hp hw

/-- A local zero extension of velocity and pressure has zero residual.
@isnad1 id=eq.2h3v.s8.df2a4768e7e0 from=translated src=- shape=742a37ff vocab=d4550cd7
-/
theorem residual_eq_zero_of_eventually_zero {u : VelocityField} {p : PressureField}
    {z : SpaceTime} (hu : u =ᶠ[𝓝 z] (fun _ => 0))
    (hp : p =ᶠ[𝓝 z] (fun _ => 0)) : navierStokesResidual u p z.1 z.2 = 0 := by
  simpa only [zero_residual] using residual_congr hu hp

/--
@isnad1 id=eventual.2h3v.s8.4971a484f43d from=translated src=- shape=3714916f vocab=d4550cd7
-/
theorem residual_eventually_zero {u : VelocityField} {p : PressureField}
    {z : SpaceTime} (hu : u =ᶠ[𝓝 z] (fun _ => 0))
    (hp : p =ᶠ[𝓝 z] (fun _ => 0)) :
    (fun w => navierStokesResidual u p w.1 w.2) =ᶠ[𝓝 z] (fun _ => 0) := by
  simpa only [zero_residual] using residual_eventuallyEq hu hp

end

end NavierStokes.ResidualRegularity
