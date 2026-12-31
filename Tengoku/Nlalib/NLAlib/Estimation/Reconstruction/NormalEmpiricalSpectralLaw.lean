import Tengoku.Nlalib.NLAlib.Estimation.Reconstruction.NormalSpectralCoordinates

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Empirical spectral laws of normal matrices

Every eigenvalue is counted with multiplicity. Integration is normalized native
functional-calculus trace, proving independence from the chosen eigenbasis.
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix
open scoped NNReal ENNReal
namespace Tengoku.Nlalib.NLAlib
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The uniform atomic law of a finite complex eigenvalue list.-/
def uniformComplexSpectralLaw (d : n → ℂ) : Measure ℂ :=
  (Fintype.card n : ℝ≥0)⁻¹ • ∑ i, Measure.dirac (d i)

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
