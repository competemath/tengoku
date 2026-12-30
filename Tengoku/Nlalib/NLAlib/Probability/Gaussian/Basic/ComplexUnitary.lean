import Tengoku.Nlalib.NLAlib.Probability.Gaussian.Basic.CircularComplex
import Tengoku.Nlalib.NLAlib.Probability.Gaussian.Basic.OrthogonalVector
import Tengoku.Nlalib.NLAlib.Matrix.Structured.Realification

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Unitary invariance of circular complex Gaussian vectors

The joint product law, and hence independence of complex coordinates, is
preserved by a unitary change of coordinates. The more general rectangular
coisometry statement also permits selecting a smaller orthonormal coordinate
family. Each real and imaginary input coordinate has distribution `N(0,1)`.
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped Matrix
namespace Tengoku.Nlalib.NLAlib

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Multiplication by an actual complex matrix agrees with multiplication by
its realification in the real and imaginary coordinate copies.
@isnad1 id=eq.0h4v.s6.ca2033db38b1 from=translated src=- shape=2a6040a4 vocab=6a516504
-/
theorem complexifyVector_mulVec_realification (U : Matrix m n ℂ) (x : n ⊕ n → ℝ) :
    complexifyVector (matrixRealification U *ᵥ x) = U *ᵥ complexifyVector x := by
  funext i
  apply Complex.ext <;>
    simp [complexifyVector, matrixRealification, Matrix.fromBlocks, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type, Complex.mul_re, Complex.mul_im,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, neg_mul, add_comm, sub_eq_add_neg]

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
