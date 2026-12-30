import Tengoku.Nlalib.NLAlib.Estimation.Reconstruction.NormalSpectralReconstruction
import Tengoku.Nlalib.NLAlib.Estimation.Reconstruction.NormalSpectralMomentTail
import Tengoku.Nlalib.NLAlib.ForMathlib.MeasureTheory.WassersteinMap

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Native normal spectral-density queries

The actual two-sided query strategy returns the positive kernel law and obeys
the source's explicit one-probe probability bound. The isometric real coordinate
transport introduces no extra dimension or metric factor.
Source: MMSUW 2026, Theorem 1.1 and Algorithms 1--2.
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
open MeasureTheory Real
open scoped Matrix
namespace Tengoku.Nlalib.NLAlib
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The native density strategy uses exactly `4M` primitive matrix or adjoint
queries, with all reconstruction performed from the observed finite array.
atlas: normal-spectral-density-query (partial)
@isnad1 id=eq.0h1v.s4.49ddb7be9d5b from=translated src=- shape=08a9c1e8 vocab=de1b075c
-/
theorem normalSpectralDensityProgram_queryCount (M : ℕ) :
    hermitianPartChebyshevCost M+hermitianPartChebyshevCost M = 4*M :=
  normalMixedMomentProgram_queryCount M

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
