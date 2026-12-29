import Tengoku.Degiorgi.DeGiorgi.WeakFormulation.ExistenceTheory

/-!
# Weak Formulation: Weighted Estimates

This module collects the weighted bilinear-form expansion and integrability
estimates used in the Caccioppoli and Moser arguments.
-/

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => AmbientSpace d

/-! ### Bilinear form expansion for smooth-product witnesses

These lemmas expand `bilinFormOfCoeff A hu (η · hw)` into its two constituent
terms. This is the key tool for the Caccioppoli / Moser absorption argument:
the bilinear form against a product test function splits into a "principal" term
(involving `η · ⟪A∇u, ∇w⟫`) and a "cross" term (involving `w · ⟪A∇u, ∇η⟫`). -/

end DeGiorgi
