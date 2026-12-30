import Tengoku.NavierStokesEuler.NavierStokes.PastExtension
import Tengoku.NavierStokesEuler.NavierStokes.SpacetimeGluing
import Tengoku.NavierStokesEuler.NavierStokes.CompactForceDecay

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Conditional candidate construction from actual residual derivative limits

The inputs are physical velocity and pressure fields and locally uniform limits
of every full derivative of their actual Navier--Stokes residual. No future force
or boundary compatibility is assumed. The force is the explicit Taylor--Borel
extension of the traced residual of the activated, zero-extended fields.

The residual limits and the existence of singular incoming fields remain
analytic hypotheses. This module does not prove the unconditional candidate.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.CandidateFromLimits

open ProblemStatement TimeLocalization

/-- Fill in the endpoint trace after extending the activated residual to
negative times by the construction in `PastExtension`.-/
def tracedResidual (u : VelocityField) (p : PressureField)
    (L : Space → FormalMultilinearSeries ℝ SpaceTime Space) : VelocityField :=
  SpacetimeEndpoint.extendTrace 1 (PastExtension.pastResidual u p)
    (fun x => (L x 0).curry0)

section Construction

variable (u : VelocityField) (p : PressureField)
variable (hu : ContDiffOn ℝ ∞ u preSingularDomain)
variable (hp : ContDiffOn ℝ ∞ p preSingularDomain)
variable (L : Space → FormalMultilinearSeries ℝ SpaceTime Space)
variable (hlim : ∀ n : ℕ, TendstoLocallyUniformly
  (fun t x => iteratedFDeriv ℝ n (fun z => navierStokesResidual u p z.1 z.2) (t, x))
  (fun x => L x n) (𝓝[<] (1 : ℝ)))

include hu hp hlim

/-- Closed-side joint smoothness is derived from the actual derivative
recurrence and the supplied locally uniform limits.
@isnad1 id=contdiff.3h3v.s11.2b1e59f976ed from=translated src=- shape=1a92653d vocab=2d1b2fd0
-/
theorem tracedResidual_smooth :
    ContDiffOn ℝ ∞ (tracedResidual u p L) (SpacetimeEndpoint.closedPast 1) := by
  apply SpacetimeEndpoint.contDiffOn_joint_extension
    (J := ftaylorSeries ℝ (PastExtension.pastResidual u p))
  · intro z _
    rfl
  · exact PastExtension.pastResidual_derivative_recurrence u p hu hp
  · intro n
    exact PastExtension.pastResidual_locallyUniform_limit u p n (fun x => L x n) (hlim n)

/--
@isnad1 id=eq.3h5v.s11.d7aafffa970d from=translated src=- shape=de60aea4 vocab=9f734f6e
-/
theorem tracedResidual_boundary_jets (n : ℕ) (x : Space) :
    iteratedFDerivWithin ℝ n (tracedResidual u p L)
      (SpacetimeEndpoint.closedPast 1) (1, x) = L x n := by
  apply SpacetimeEndpoint.boundary_jets_eq_limits
    (J := ftaylorSeries ℝ (PastExtension.pastResidual u p))
  · intro z _
    rfl
  · exact PastExtension.pastResidual_derivative_recurrence u p hu hp
  · intro k
    exact PastExtension.pastResidual_locallyUniform_limit u p k (fun y => L y k) (hlim k)

omit hu hp in
/--
@isnad1 id=unitspat.3h3v.s10.c9b7879259bd from=translated src=- shape=29101241 vocab=a6a290b2
-/
theorem tracedResidual_periodic
    (huper : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) u)
    (hpper : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) p) :
    UnitSpatialPeriodsOn univ (tracedResidual u p L) := by
  apply SpacetimeEndpoint.unit_periods_joint_extension
    (J := ftaylorSeries ℝ (PastExtension.pastResidual u p))
  · intro z _
    rfl
  · exact PastExtension.pastResidual_locallyUniform_limit u p 0 (fun x => L x 0) (hlim 0)
  · exact PastExtension.pastResidual_periodic u p huper hpper

/-- The specified force: glue the traced past residual to the Taylor--Borel
series of its actual normal jets. No force is an input to this definition.-/
def force : VelocityField :=
  SpacetimeGluing.smoothExtension 1 (tracedResidual u p L)
    (tracedResidual_smooth u p hu hp L hlim)

/--
@isnad1 id=contdiff.3h3v.s11.b5460b326a8c from=translated src=- shape=627b4374 vocab=15e0f077
-/
theorem force_smooth : ContDiff ℝ ∞ (force u p hu hp L hlim) :=
  SpacetimeGluing.smoothExtension_contDiff (tracedResidual_smooth u p hu hp L hlim)

/--
@isnad1 id=unitspat.5h3v.s11.d375d7b9e569 from=translated src=- shape=5c843c86 vocab=6ab8a279
-/
theorem force_periodic
    (huper : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) u)
    (hpper : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) p) :
    UnitSpatialPeriodsOn univ (force u p hu hp L hlim) := by
  apply SpacetimeGluing.smoothExtension_unit_periods (tracedResidual_smooth u p hu hp L hlim)
  intro t _ x i
  exact tracedResidual_periodic u p L hlim huper hpper t (mem_univ t) x i

/-- The force agrees with the actual activated residual throughout the
whole past, not just on an arbitrarily short terminal overlap.
@isnad1 id=eq.4h5v.s11.7791f00b7ef4 from=translated src=- shape=b264710e vocab=daca3c6e
-/
theorem force_eq_pastResidual {t : ℝ} (ht : t < 1) (x : Space) :
    force u p hu hp L hlim (t, x) = PastExtension.pastResidual u p (t, x) := by
  calc
    _ = tracedResidual u p L (t, x) :=
      SpacetimeGluing.smoothExtension_eqOn_past
        (tracedResidual_smooth u p hu hp L hlim)
        (show (t, x) ∈ SpacetimeGluing.past 1 from ⟨ht.le, mem_univ x⟩)
    _ = _ := SpacetimeEndpoint.extendTrace_of_lt (z := (t, x)) ht

/--
@isnad1 id=eq.5h5v.s11.3a2510816118 from=translated src=- shape=a5c62964 vocab=fc3c5dc5
-/
theorem force_eq_activated_residual {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (x : Space) :
    force u p hu hp L hlim (t, x) =
      navierStokesResidual (activatedVelocity u) (activatedPressure p) t x := by
  rw [force_eq_pastResidual u p hu hp L hlim ht1 x]
  exact PastExtension.pastResidual_eq_activated u p ht0 x

/--
@isnad1 id=eq.4h5v.s11.72890baafdc5 from=translated src=- shape=43b33504 vocab=d25d9f6b
-/
theorem force_zero_from {t : ℝ} (ht : 2 ≤ t) (x : Space) :
    force u p hu hp L hlim (t, x) = 0 :=
  SpacetimeGluing.smoothExtension_zero_from
    (tracedResidual_smooth u p hu hp L hlim) (by linarith) x

/--
@isnad1 id=compactf.3h3v.s11.b6ba601a6684 from=translated src=- shape=ed49c5f8 vocab=56b7d0a4
-/
theorem force_time_support : CompactFutureTimeSupport (force u p hu hp L hlim) :=
  ⟨2, by norm_num, fun t ht x => force_zero_from u p hu hp L hlim ht x⟩

/-- Every full spacetime boundary derivative is exactly its supplied limit.
@isnad1 id=eq.3h5v.s11.813570582e59 from=translated src=- shape=7fc9072d vocab=113cb9d4
-/
theorem force_boundary_jets (n : ℕ) (x : Space) :
    iteratedFDeriv ℝ n (force u p hu hp L hlim) (1, x) = L x n := by
  calc
    _ = iteratedFDerivWithin ℝ n (tracedResidual u p L)
        (SpacetimeEndpoint.closedPast 1) (1, x) :=
      SpacetimeGluing.smoothExtension_iteratedFDeriv
        (tracedResidual_smooth u p hu hp L hlim) n
        ⟨mem_Iic.mpr (le_refl (1 : ℝ)), mem_univ x⟩
    _ = L x n := tracedResidual_boundary_jets u p hu hp L hlim n x

/-- The same conclusion for every ordered choice of time/spatial coordinate
directions and every output component. The constant is uniform in these choices.
@isnad1 id=ex.6h5v.s12.6ed1bb85feeb from=translated src=- shape=36fa7559 vocab=80d57f2e
-/
theorem force_mixed_derivative_decay
    (huper : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) u)
    (hpper : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) p)
    (m : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : Space,
      ∀ directions : Fin m → Fin 4, ∀ j : Fin 3,
        |(iteratedFDeriv ℝ m (force u p hu hp L hlim) (t, x)
          (fun i => CompactForceDecay.spacetimeCoordinate (directions i))) j| ≤
          C * (1 + t) ^ (-K) :=
  CompactForceDecay.mixed_coordinate_decay (force u p hu hp L hlim)
    (force_smooth u p hu hp L hlim) (force_periodic u p hu hp L hlim huper hpper)
    (force_time_support u p hu hp L hlim) m K hK

/-- The constructed force and activated fields satisfy the original explicit
candidate specification. No force or closed-side regularity is assumed.
@isnad1 id=candidat.7h3v.s11.4efe427f7585 from=translated src=- shape=af3ce47e vocab=3a120f97
-/
theorem candidate_properties
    (huper : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) u)
    (hpper : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) p)
    (hdiv : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : Space, spatialDivergence u t x = 0)
    (hunbounded : SpeedUnboundedAtOne u) :
    CandidateProperties (activatedVelocity u) (activatedPressure p) (force u p hu hp L hlim) := by
  refine ⟨activatedVelocity_smooth u hu, activatedPressure_smooth p hp,
    (force_smooth u p hu hp L hlim).contDiffOn,
    activatedVelocity_periodic u _ huper, activatedPressure_periodic p _ hpper,
    ?_, activatedVelocity_zero_initial u, force_time_support u p hu hp L hlim,
    activatedVelocity_divergence_free u hu hdiv, ?_,
    activatedVelocity_speed_unbounded u hunbounded⟩
  · intro t _ x i
    exact force_periodic u p hu hp L hlim huper hpper t (mem_univ t) x i
  · intro t ht x
    exact (force_eq_activated_residual u p hu hp L hlim ht.1.le ht.2 x).symm

/-- All force conclusions belong to the same constructed witness. The
remaining hypotheses include the actual residual limits and singular velocity.
@isnad1 id=ex.7h3v.s12.bd82d58b4254 from=translated src=- shape=91211b47 vocab=cc1127db
-/
theorem exists_candidate_force
    (huper : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) u)
    (hpper : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) p)
    (hdiv : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : Space, spatialDivergence u t x = 0)
    (hunbounded : SpeedUnboundedAtOne u) :
    ∃ F : VelocityField,
      CandidateProperties (activatedVelocity u) (activatedPressure p) F ∧
      ContDiff ℝ ∞ F ∧ UnitSpatialPeriodsOn univ F ∧
      (∀ t : ℝ, 2 ≤ t → ∀ x : Space, F (t, x) = 0) ∧
      (∀ n : ℕ, ∀ x : Space, iteratedFDeriv ℝ n F (1, x) = L x n) ∧
      (∀ m : ℕ, ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 < C ∧
        ∀ t : ℝ, 0 ≤ t → ∀ x : Space, ∀ directions : Fin m → Fin 4, ∀ j : Fin 3,
          |(iteratedFDeriv ℝ m F (t, x)
            (fun i => CompactForceDecay.spacetimeCoordinate (directions i))) j| ≤
            C * (1 + t) ^ (-K)) := by
  refine ⟨force u p hu hp L hlim,
    candidate_properties u p hu hp L hlim huper hpper hdiv hunbounded,
    force_smooth u p hu hp L hlim, force_periodic u p hu hp L hlim huper hpper,
    ?_, force_boundary_jets u p hu hp L hlim, ?_⟩
  · intro t ht x
    exact force_zero_from u p hu hp L hlim ht x
  · intro m K hK
    exact force_mixed_derivative_decay u p hu hp L hlim huper hpper m K hK

/-- Conditional reduction of the primary existential target to the stated
physical fields and locally uniform limits of all actual residual derivatives.
@isnad1 id=candidat.7h3v.s11.9230c99fae12 from=translated src=- shape=ff46706f vocab=1b5bd44e
-/
theorem candidateStatement_of_residual_limits
    (huper : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) u)
    (hpper : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) p)
    (hdiv : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : Space, spatialDivergence u t x = 0)
    (hunbounded : SpeedUnboundedAtOne u) : candidateStatement :=
  ⟨activatedVelocity u, activatedPressure p, force u p hu hp L hlim,
    candidate_properties u p hu hp L hlim huper hpper hdiv hunbounded⟩

end Construction

end NavierStokes.CandidateFromLimits
