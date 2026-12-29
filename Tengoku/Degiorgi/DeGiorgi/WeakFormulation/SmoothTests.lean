import Tengoku.Degiorgi.DeGiorgi.WeakFormulation.SolutionInterfaces

/-!
# Weak Formulation: Smooth Test Functions

This module packages the smooth compactly supported test functions used to
bridge between classical gradients and the Sobolev weak-formulation layer.
-/

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => AmbientSpace d

/-! ## Smooth Test Functions And L² Coefficient Operator -/

/-- Smooth compactly supported test functions supported in `Ω`.-/
def IsSmoothTestOn (Ω : Set E) (u : E → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω

/-- Classical gradient field of a smooth scalar function.-/
noncomputable def smoothGradField (u : E → ℝ) : E → E :=
  fun x => WithLp.toLp 2 fun i => (fderiv ℝ u x) (EuclideanSpace.single i 1)

/-- Canonical `W^{1,2}` witness on `Ω` carried by a smooth compactly supported
test function supported in `Ω`.-/
noncomputable def smoothTestWitness
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : IsSmoothTestOn Ω u) :
    MemW1pWitness 2 u Ω where
  memLp := (hu.1.continuous.memLp_of_hasCompactSupport hu.2.1).restrict Ω
  weakGrad := smoothGradField u
  weakGrad_component_memLp := by
    intro i
    have hderiv_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1)) :=
      (hu.1.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const
    exact
      (hderiv_smooth.continuous.memLp_of_hasCompactSupport
        (hu.2.1.fderiv_apply (𝕜 := ℝ) _)).restrict Ω
  isWeakGrad := by
    intro i
    simpa [smoothGradField, PiLp.toLp_apply] using
      (HasWeakPartialDeriv.of_contDiff (Ω := Ω) (i := i) (f := u) hΩ
        (hu.1.of_le (by norm_cast)))

/-- The `L²` gradient class carried by a Sobolev witness.-/
noncomputable def gradLpOfWitness
    {Ω : Set E} {u : E → ℝ} (hu : MemW1pWitness 2 u Ω) :
    MeasureTheory.Lp E 2 (volume.restrict Ω) :=
  hu.weakGrad_memLp.toLp hu.weakGrad

/-- The `L²` class carried by a smooth test function on `Ω`.-/
noncomputable def smoothFunToLp
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : IsSmoothTestOn Ω u) :
    MeasureTheory.Lp ℝ 2 (volume.restrict Ω) :=
  (smoothTestWitness hΩ hu).memLp.toLp u

/-- The `L²` gradient class carried by a smooth test function on `Ω`.-/
noncomputable def smoothGradToLp
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : IsSmoothTestOn Ω u) :
    MeasureTheory.Lp E 2 (volume.restrict Ω) :=
  gradLpOfWitness (smoothTestWitness hΩ hu)

end DeGiorgi
