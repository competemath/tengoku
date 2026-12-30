import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.GradedPresentationMap
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.GradedPresentationKernel
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.PrincipalInitialRelation

namespace OAI

/-!
# The actual associated graded presentation for the source hypersurface

This identifies the Rees special fiber of the source quotient filtration with
the exact degeneration ring `Obstruction.G`, with its independent generators.
-/

noncomputable section

namespace StableCoordinate.AssociatedGradedPresentation

open MvPolynomial Obstruction WeightedInitial Filtration GradedPresentationMap

/-- The two source-weight APIs describe precisely the same integer weight.-/
theorem monomialWeight_eq_weight :
    Filtration.monomialWeight = Finsupp.weight presentationWeight := by
  apply Finsupp.addHom_ext
  intro i n
  rw [Finsupp.weight_single]
  fin_cases i <;> simp [Filtration.monomialWeight, presentationWeight ]

variable (k : Type*) [CommRing k]

variable {k}
variable {A : Type*} [CommRing A] [Algebra k A]

variable (k)

/-- The actual polynomial presentation map of the source hypersurface.-/
abbrev quotientMap : P k 5 →ₐ[k] Obstruction.A k := Ideal.Quotient.mkₐ k (idealA k)

variable [IsDomain k]

end StableCoordinate.AssociatedGradedPresentation

end

end OAI
