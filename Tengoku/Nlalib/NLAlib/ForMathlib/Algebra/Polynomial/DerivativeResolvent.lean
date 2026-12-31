import Tengoku.Seed.Algebra.Polynomial.SumIteratedDerivative
import Tengoku.Seed.Tactic.FieldSimp
import Tengoku.Seed.Tactic.Ring

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Finite polynomial derivative resolvents

For a nonzero scalar `a`, the inverse of `a I-D` on polynomials is a finite
weighted sum of derivatives. The coefficient support makes this a linear map.
Source: nilpotent finite geometric series; focused reciprocal exponential reroute.
-/

noncomputable section
open Finset
namespace Polynomial
variable {𝕜 : Type*} [Field 𝕜]

/-- The finite inverse of `a I-D`, expressed through the finite derivative
coefficient support. At zero scalar it is the total zero map.-/
def derivativeResolvent (a : 𝕜) : 𝕜[X] →ₗ[𝕜] 𝕜[X] :=
  Finsupp.lsum ℕ (fun k => (a⁻¹)^(k+1) • LinearMap.id) ∘ₗ derivativeFinsupp

end Polynomial
