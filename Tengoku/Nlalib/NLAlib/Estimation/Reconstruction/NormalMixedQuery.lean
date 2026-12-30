import Tengoku.Nlalib.NLAlib.Estimation.Reconstruction.NormalMixedMoments
import Tengoku.Nlalib.NLAlib.Estimation.Reconstruction.NormalSpectralCoordinates
import Tengoku.Nlalib.NLAlib.Krylov.QueryModel.AdjointChebyshev
import Tengoku.Nlalib.NLAlib.Krylov.QueryModel.ChebyshevArithmetic

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Native two-sided queries compute the actual normal spectral moments

The strategy receives only the initial vector and degree before the oracle is
supplied. Its exact output is the basis-independent spectral moment matrix.
The scalar-expression accounting includes both recurrences and the cross-Gram.
Source: MMSUW 2026, Lemma 2.1, Algorithm 1 and Section 2.4.
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
open scoped Matrix
open MeasureTheory
namespace Tengoku.Nlalib.NLAlib
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Every response history of the native recurrence has the advertised
dimension-linear, degree-quadratic scalar work, including normalization and
every output entry. Matrix-vector products are charged separately as queries.
atlas: normal-matrix-mixed-chebyshev-moments (partial)
@isnad1 id=le.0h7v.s7.6cc15c83f2a5 from=translated src=- shape=711397b7 vocab=aa10fa00
-/
theorem normalMixedScalarWork_le (M : ℕ)
    (matrixResponse adjointResponse previous : Bool → Fin M → n → ℂ)
    (X Y : Matrix n (Fin (M+1)) ℂ) :
    normalMixedScalarWork M matrixResponse adjointResponse previous X Y ≤
      13*Fintype.card n*(M+1)^2 :=
  (normalMixedScalarWork_le_budget M matrixResponse adjointResponse previous X Y).trans
    (normalMixedArithmeticBudget_le _ _)

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
