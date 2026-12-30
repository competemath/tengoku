module

public import Tengoku

/-!
# Volumes of Balls

Lemmas computing the volume of balls in Euclidean space.
-/

@[expose] public section
namespace Tengoku.SpherePackingOrig end Tengoku.SpherePackingOrig open Tengoku.SpherePackingOrig 
/- This file contains several (semi-adhoc) lemmas about volume of balls, e.g. that they are positive
generally, or 0 over (ι → ℝ) if ι is Empty. -/

open Metric MeasureTheory MeasureSpace ENNReal

variable {r : ℝ} {ι : Type*} [Fintype ι]

/--
@isnad1 id=lt.1h3v.s8.398e062ba42f from=translated src=- shape=63003adc vocab=147526d6
-/
theorem EuclideanSpace.volume_ball_pos [Nonempty ι] (x : EuclideanSpace ℝ ι) (hr : 0 < r) :
    0 < volume (ball x r) :=
  -- `volume` on `EuclideanSpace` is an `IsOpenPosMeasure`, so this is mathlib's
  -- `Metric.measure_ball_pos`.
  Metric.measure_ball_pos volume x hr

open Classical in
@[implicit_reducible]
noncomputable def Fintype.ofSingletonOnly (α : Type*) [Subsingleton α] : Fintype α :=
  if h : Nonempty α then
    Fintype.ofSubsingleton (Classical.choice h)
  else
    @Fintype.ofIsEmpty _ (not_nonempty_iff.mp h)

-- `volume_subsingleton` is now mathlib's `Set.Subsingleton.measure_zero`
-- (`((Set.subsingleton_coe s).mp hs).measure_zero volume`).

/--
@isnad1 id=subsingl.0h3v.s5.76122eff5614 from=translated src=- shape=b14b2807 vocab=c0dedca1
-/
theorem EuclideanSpace.ball_subsingleton [IsEmpty ι]
    (x : EuclideanSpace ℝ ι) : Subsingleton (ball x r) := by
  apply Subsingleton.intro
  intro ⟨x, _⟩ ⟨y, _⟩
  congr 1
  ext t
  exact False.elim (IsEmpty.false t)

/--
@isnad1 id=lt.0h3v.s8.e5417d7a8ff5 from=translated src=- shape=08dab93e vocab=1e77001e
-/
theorem EuclideanSpace.volume_ball_lt_top [NullSingletonClass (volume : Measure (EuclideanSpace ℝ ι))]
    (x : EuclideanSpace ℝ ι) : volume (ball x r) < ⊤ :=
  -- `volume` is finite on compacts, so this is mathlib's `MeasureTheory.measure_ball_lt_top`.
  measure_ball_lt_top
-- Tengoku: root names of this library moved to Tengoku.SpherePackingOrig so they do not collide with other libraries (generated)
