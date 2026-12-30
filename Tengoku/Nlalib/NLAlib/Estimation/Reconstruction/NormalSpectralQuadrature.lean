import Tengoku.Nlalib.NLAlib.Estimation.Reconstruction.NormalSpectralReconstruction
import Tengoku.Nlalib.NLAlib.Probability.Transforms.TensorChebyshevQuadratureArithmetic
import Tengoku.Nlalib.NLAlib.ForMathlib.MeasureTheory.WassersteinMap

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Finite positive normal spectral reconstruction from native queries

The observed moment table is read by the existing `normalMomentTable` adapter.
Two separable scalar transforms produce the actual positive density samples.
The finite output keeps the same `4M` matrix/adjoint query budget.
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Real
open scoped ENNReal NNReal
namespace Tengoku.Nlalib.NLAlib
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Oracle-free positive quadrature readout from the observed mixed-moment table.-/
def normalMomentQuadratureLaw (M : ℕ) (Γ : Matrix (Fin (M+1)) (Fin (M+1)) ℂ) : Measure ℂ :=
  (tensorChebyshevQuadratureLawOfMoments M
    (fun j k => normalMomentTable M Γ ![j.val,k.val])).map Complex.orthonormalBasisOneI.repr.symm

omit [Fintype n] [DecidableEq n] in
/-- All supplied observed tables admit the actual separable cubic scalar readout.
atlas: normal-spectral-density-query (partial)
@isnad1 id=le.0h2v.s7.50cd5ece618a from=translated src=- shape=ec01c8bd vocab=ce6a66e7
-/
theorem normalMomentQuadratureScalarWork_le (M : ℕ)
    (Γ : Matrix (Fin (M+1)) (Fin (M+1)) ℂ) :
    tensorChebyshevQuadratureScalarWork M (fun j k => normalMomentTable M Γ ![j.val,k.val]) ≤
      9*(M+1)^3 := tensorChebyshevQuadratureScalarWork_le _ _

/-- The positive finite-law strategy is selected before receiving the oracle.-/
def normalSpectralQuadratureProgram (b : n → ℂ) (M : ℕ) :
    QueryProgram (Bool × (n → ℂ)) (n → ℂ) (Measure ℂ)
      (hermitianPartChebyshevCost M+hermitianPartChebyshevCost M) :=
  (normalMixedMomentProgram b M).map (normalMomentQuadratureLaw M)

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
