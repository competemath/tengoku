import Tengoku.Nlalib.NLAlib.Estimation.Reconstruction.NormalSpectralLaw
import Tengoku.Nlalib.NLAlib.Polynomial.FunctionApproximation.ChebyshevCube

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Isometric real coordinates for complex spectral laws

Mathlib's orthonormal basis `(1,i)` identifies the complex plane with real
Euclidean two-space, so the transport has no distortion of distance.
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
open scoped Matrix
open MeasureTheory
namespace Tengoku.Nlalib.NLAlib
variable {n : Type*} [Fintype n] [DecidableEq n]

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
