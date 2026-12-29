import Tengoku.Degiorgi.DeGiorgi.SobolevSpace
import Tengoku.Degiorgi.DeGiorgi.Poincare
import Tengoku.Degiorgi.DeGiorgi.EllipticCoefficients

/-!
# Weak Formulation: Bilinear Form And Right-Hand Sides

This module develops the coefficient bilinear form and the divergence-form
right-hand-side functionals used throughout the variational theory.
-/

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => AmbientSpace d

/-- Pointwise bilinear-form integrand associated to an elliptic coefficient
field and two Sobolev witnesses.-/
def bilinFormIntegrandOfCoeff {Ω : Set E} {u v : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω) (hv : MemW1pWitness 2 v Ω) : E → ℝ :=
  fun x => ⟪matMulE (A.a x) (hu.weakGrad x), hv.weakGrad x⟫_ℝ

/-- The weak bilinear form `a_A(u,v) = ∫_Ω ⟪A∇u, ∇v⟫`.-/
noncomputable def bilinFormOfCoeff {Ω : Set E} {u v : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω) (hv : MemW1pWitness 2 v Ω) : ℝ :=
  ∫ x in Ω, bilinFormIntegrandOfCoeff A hu hv x

/-- Pointwise divergence-form RHS integrand `⟪F, ∇v⟫`.-/
def divergenceRHSIntegrandOfField {Ω : Set E} {v : E → ℝ}
    (F : E → E) (hv : MemW1pWitness 2 v Ω) : E → ℝ :=
  fun x => ⟪F x, hv.weakGrad x⟫_ℝ

/-- The divergence-form RHS functional `v ↦ -∫_Ω ⟪F, ∇v⟫`.-/
noncomputable def divergenceRHSOfField {Ω : Set E} {v : E → ℝ}
    (F : E → E) (hv : MemW1pWitness 2 v Ω) : ℝ :=
  -∫ x in Ω, divergenceRHSIntegrandOfField F hv x

/-- A witness-independent RHS on raw functions obtained by choosing a witness
when `v ∈ H₀¹(Ω)` and returning `0` otherwise.-/
noncomputable def weakProblemRHSOfField {Ω : Set E}
    (F : E → E) : (E → ℝ) → ℝ := by
  classical
  intro v
  exact
    if hv0 : MemH01 v Ω then
      divergenceRHSOfField F (DeGiorgi.MemW1p.someWitness (MemW01p.memW1p hv0))
    else
      0

/-- Raw-function RHS for the lifted Dirichlet problem with boundary datum
`u₀`.-/
noncomputable def weakProblemRHSOfFieldAndDatum {Ω : Set E}
    (A : EllipticCoeff d Ω) (F : E → E)
    {u₀ : E → ℝ} (hu₀ : MemW1pWitness 2 u₀ Ω) :
    (E → ℝ) → ℝ := by
  classical
  intro v
  exact
    if hv0 : MemH01 v Ω then
      let hv0w : MemW1pWitness 2 v Ω :=
        DeGiorgi.MemW1p.someWitness (MemW01p.memW1p hv0)
      divergenceRHSOfField F hv0w - bilinFormOfCoeff A hu₀ hv0w
    else
      0

end DeGiorgi
