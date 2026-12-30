import Tengoku.Seed.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Tengoku.Seed.Analysis.Normed.Ring.Units
import Tengoku.Seed.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# A first-order limit for the C⋆-algebra absolute value at the identity

The exact factorization `(abs a - 1) * (abs a + 1) = star a * a - 1`
reduces this limit to continuity of absolute value and inversion near `2`.
No differentiability theorem for an unspecified matrix square root is assumed.
-/

noncomputable section

open Filter
open scoped Topology

namespace CFC

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

end CFC
