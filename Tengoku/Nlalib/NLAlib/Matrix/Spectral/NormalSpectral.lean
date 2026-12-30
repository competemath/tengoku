import Tengoku.Seed.Analysis.Matrix.Spectrum
import Tengoku.Seed.Analysis.InnerProductSpace.JointEigenspace
import Tengoku.Seed.Analysis.CStarAlgebra.Matrix

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Spectral theorem for complex normal matrices

A normal matrix's Hermitian real and imaginary parts commute. Their joint
orthogonal eigenspaces supply a unitary eigenbasis without a Schur theorem.
Source: Horn–Johnson (2013), Theorems 2.5.3 and 2.5.15;
atlas `normal-matrices`.
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
set_option maxHeartbeats 800000
open scoped Matrix ComplexStarModule
open Complex

namespace Tengoku.Nlalib.NLAlib

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
/-- A unitary diagonalization implies normality. Source: Horn–Johnson
(2013), Theorem 2.5.3; diagonal entries may be arbitrary complex numbers.
atlas: normal-matrices (partial)
@isnad1 id=eq.1h4v.s9.7b81fc70d075 from=translated src=- shape=ca5c593c vocab=dbe05abf
-/
theorem mul_conjTranspose_eq_conjTranspose_mul_of_unitary_diagonalization
    {A : Matrix n n ℂ} (U : Matrix.unitaryGroup n ℂ) (d : n → ℂ)
    (hA : A = (U : Matrix n n ℂ) * Matrix.diagonal d * (U : Matrix n n ℂ)ᴴ) :
    A * Aᴴ = Aᴴ * A := by
  have hUU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  rw [hA]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc (U : Matrix n n ℂ)ᴴ (U : Matrix n n ℂ),
    hUU, Matrix.one_mul]
  have hD : d * star d = star d * d := funext fun i => mul_comm (d i) (star (d i))
  rw [← Matrix.mul_assoc (Matrix.diagonal d), ← Matrix.mul_assoc (Matrix.diagonal (star d)),
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  change (U : Matrix n n ℂ) * (Matrix.diagonal (d * star d) * (U : Matrix n n ℂ)ᴴ) =
    (U : Matrix n n ℂ) * (Matrix.diagonal (star d * d) * (U : Matrix n n ℂ)ᴴ)
  rw [hD]

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
