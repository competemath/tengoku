import Tengoku.Nlalib.NLAlib.Estimation.Reconstruction.NormalSpectralLaw
import Tengoku.Nlalib.NLAlib.Polynomial.FunctionApproximation.ChebyshevTensor
import Tengoku.Nlalib.NLAlib.Polynomial.FunctionApproximation.ChebyshevPolynomial
import Tengoku.Nlalib.NLAlib.Matrix.Functions.PolynomialVectors
import Tengoku.Seed.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.RealImaginaryPart

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Mixed polynomial moments of a normal matrix

The commuting native Hermitian real and imaginary parts encode the two spectral
coordinates. The integral is a cross inner product of two polynomial vectors.
Source: MMSUW 2026, Section 2.1, Lemma 2.1 and equation (2.5).
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
open scoped Matrix
open MeasureTheory Polynomial
namespace Tengoku.Nlalib.NLAlib
variable {n : Type*} [Fintype n] [DecidableEq n]

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
