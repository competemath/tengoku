import Tengoku.Nlalib.NLAlib.Matrix.Functions.Basic
import Tengoku.Seed.Tactic.Ring

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/
namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
/-!
# Generalized Klein inequality

`generalized_klein`: if `∑ᵢ fᵢ(a) gᵢ(h) ≥ 0` for all `a, h ∈ I`, then
`∑ᵢ Re tr (fᵢ(A) gᵢ(H)) ≥ 0` for Hermitian `A`, `H` (over `[RCLike 𝕜]`) with spectra in `I`.
Tropp 2015, Prop. 8.3.5. Atlas: `operator-monotone-convex`.
-/
open scoped Matrix.Norms.L2Operator ComplexOrder
open Matrix

namespace Tengoku.Nlalib.NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {d : Type*} [Fintype d] [DecidableEq d]

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
