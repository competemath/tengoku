import Tengoku.Nlalib.NLAlib.Matrix.Basic.Orthonormal
import Tengoku.Seed.Data.Complex.BigOperators
import Tengoku.Seed.Analysis.Complex.Basic
import Tengoku.Seed.LinearAlgebra.Matrix.Block
import Tengoku.Seed.LinearAlgebra.Matrix.Trace

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Realification of complex matrices

The real matrix of a complex-linear map in real and imaginary coordinates is
`[[Re A,-Im A],[Im A,Re A]]`. This construction preserves multiplication and
adjoints and doubles the real trace. It supports transporting real Schatten
inequalities and orthogonal Gaussian invariance to complex matrices.
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
open scoped Matrix
namespace Tengoku.Nlalib.NLAlib

variable {m n p : Type*}

/-- The real matrix of a complex matrix acting on real and imaginary parts.-/
def matrixRealification (A : Matrix m n ℂ) : Matrix (m ⊕ m) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (fun i j => (A i j).re) (fun i j => -(A i j).im)
    (fun i j => (A i j).im) (fun i j => (A i j).re)

/-- Realification preserves addition.
@isnad1 id=eq.0h4v.s6.11a493abae69 from=translated src=- shape=7fa00c50 vocab=4b6f5e64
-/
@[simp] theorem matrixRealification_add (A B : Matrix m n ℂ) :
    matrixRealification (A+B) = matrixRealification A + matrixRealification B := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.fromBlocks, matrixRealification, add_comm]

/-- Realification sends zero to zero.
@isnad1 id=eq.0h2v.s5.aecad5547cdf from=translated src=- shape=84dcfed4 vocab=cc717bbf
-/
@[simp] theorem matrixRealification_zero : matrixRealification (0 : Matrix m n ℂ) = 0 := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.fromBlocks, matrixRealification, add_comm]

/-- Realification preserves negation.
@isnad1 id=eq.0h3v.s5.6b4eecd7029a from=translated src=- shape=fb6d492d vocab=c5e34389
-/
@[simp] theorem matrixRealification_neg (A : Matrix m n ℂ) :
    matrixRealification (-A) = -matrixRealification A := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.fromBlocks, matrixRealification, add_comm]

/-- Realification preserves subtraction.
@isnad1 id=eq.0h4v.s6.6e2402523b67 from=translated src=- shape=7fa00c50 vocab=df2f150d
-/
@[simp] theorem matrixRealification_sub (A B : Matrix m n ℂ) :
    matrixRealification (A-B) = matrixRealification A - matrixRealification B := by
  rw [sub_eq_add_neg,matrixRealification_add,matrixRealification_neg,←sub_eq_add_neg]

/-- Realification commutes with real scalar multiplication.
@isnad1 id=eq.0h4v.s6.2c8640bd62c7 from=translated src=- shape=b42196bc vocab=37128445
-/
@[simp] theorem matrixRealification_smul (r : ℝ) (A : Matrix m n ℂ) :
    matrixRealification (r • A) = r • matrixRealification A := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.fromBlocks, matrixRealification, add_comm] <;> ring

/-- Realification sends the complex identity matrix to the real identity.
@isnad1 id=eq.0h1v.s6.561671943c7f from=translated src=- shape=26de6651 vocab=ae68a624
-/
@[simp] theorem matrixRealification_one [DecidableEq n] :
    matrixRealification (1 : Matrix n n ℂ) = 1 := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.fromBlocks, matrixRealification, Matrix.one_apply, apply_ite]

/-- The real matrix of a product is the product of the real matrices.
@isnad1 id=eq.0h5v.s6.019b6780df1b from=translated src=- shape=2c6718f2 vocab=c62ec782
-/
@[simp] theorem matrixRealification_mul [Fintype n] (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    matrixRealification (A*B) = matrixRealification A * matrixRealification B := by
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.fromBlocks, matrixRealification, Matrix.mul_apply, Fintype.sum_sum_type,
      Complex.mul_re, Complex.mul_im, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, mul_neg, neg_mul, add_comm, sub_eq_add_neg]

/-- The complex adjoint becomes real transposition under realification.
@isnad1 id=eq.0h3v.s5.755593e1a7ef from=translated src=- shape=849d105f vocab=be9c2161
-/
@[simp] theorem matrixRealification_conjTranspose (A : Matrix m n ℂ) :
    matrixRealification Aᴴ = (matrixRealification A)ᵀ := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.fromBlocks, matrixRealification, Matrix.conjTranspose_apply]

/-- A unitary matrix realifies to a real matrix with orthonormal columns.
@isnad1 id=hasortho.1h3v.s5.d3100fe179e7 from=translated src=- shape=eebfe0cb vocab=450ef29d
-/
theorem HasOrthonormalCols.realification [Fintype m] [DecidableEq n]
    {A : Matrix m n ℂ} (hA : HasOrthonormalCols A) :
    HasOrthonormalCols (matrixRealification A) := by
  change (matrixRealification A)ᴴ * matrixRealification A = 1
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,←matrixRealification_conjTranspose,
    ←matrixRealification_mul,hA.conjTranspose_mul_self,matrixRealification_one]

/-- The real trace of a realification is twice the real part of the complex
trace, including the zero-dimensional case.
@isnad1 id=eq.0h2v.s5.c02103f4d207 from=translated src=- shape=2f711b76 vocab=0028c4a2
-/
theorem trace_matrixRealification [Fintype n] (A : Matrix n n ℂ) :
    (matrixRealification A).trace = 2 * A.trace.re := by
  simp [Matrix.fromBlocks, matrixRealification, Matrix.trace, Fintype.sum_sum_type, map_sum]
  ring

/-- Realification commutes with simultaneous relabeling of the two coordinate
copies on each side.
@isnad1 id=eq.0h7v.s7.afa5012f3599 from=translated src=- shape=4e3ab043 vocab=4acfb16c
-/
theorem matrixRealification_reindex {r s : Type*} (A : Matrix m n ℂ)
    (em : m ≃ r) (en : n ≃ s) :
    matrixRealification (A.reindex em en) =
      (matrixRealification A).reindex (Equiv.sumCongr em em) (Equiv.sumCongr en en) := by
  ext i j
  cases i <;> cases j <;> simp [matrixRealification, Matrix.fromBlocks, Matrix.reindex_apply]

/-- Realification of a real diagonal is the diagonal with every real entry
repeated on its real and imaginary coordinate copies.
@isnad1 id=eq.0h2v.s5.66f59375f257 from=translated src=- shape=1b9b011e vocab=35f06887
-/
theorem matrixRealification_diagonal_ofReal [DecidableEq n] (d : n → ℝ) :
    matrixRealification (Matrix.diagonal (fun i => (d i : ℂ))) =
      Matrix.diagonal (Sum.elim d d) := by
  ext i j
  cases i <;> cases j <;>
    simp [matrixRealification, Matrix.fromBlocks, Matrix.diagonal_apply, apply_ite] <;>
      split_ifs <;> simp_all

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
