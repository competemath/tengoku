import Tengoku.Degiorgi.DeGiorgi.WeakFormulation.CoefficientOperator
import Tengoku

/-!
# Weak Formulation: Existence Theory

This module develops the Lax-Milgram existence argument, stability and
uniqueness, and the Dirichlet and `A`-harmonic replacement consequences built
from the coefficient-operator layer.
-/

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => AmbientSpace d

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

/-! ## Weak Problem Existence (Lax-Milgram) -/

/-- Weak solution of the inhomogeneous Dirichlet problem with boundary datum
`u₀` and divergence-form right-hand side `div F`.-/
def IsDirichletWeakSolutionOfDivergenceData
    {Ω : Set E}
    (A : EllipticCoeff d Ω)
    (u₀ : E → ℝ)
    (F : E → E)
    (u : E → ℝ) : Prop :=
  MemW1p 2 u Ω ∧
  MemW01p 2 (fun x => u x - u₀ x) Ω ∧
  ∀ (hu : MemW1pWitness 2 u Ω) (v : E → ℝ), MemH01 v Ω →
    ∀ (hv : MemW1pWitness 2 v Ω),
      bilinFormOfCoeff A hu hv = divergenceRHSOfField F hv

end DeGiorgi
