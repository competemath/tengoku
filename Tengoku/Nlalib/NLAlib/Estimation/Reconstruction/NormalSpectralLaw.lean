import Tengoku.Nlalib.NLAlib.Matrix.Spectral.NormalSpectral
import Tengoku.Nlalib.NLAlib.Matrix.Functions.ComplexCalculus
import Tengoku.Nlalib.NLAlib.Matrix.Basic.QuadForm
import Tengoku.Nlalib.NLAlib.Matrix.Norms.Core
import Tengoku.Seed.MeasureTheory.Integral.Bochner.Basic
import Tengoku.Seed.MeasureTheory.Measure.HasOuterApproxClosed

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Vector-weighted spectral laws of normal matrices

A unitary eigenbasis gives the finite atomic law with squared spectral-coordinate
weights. Integrals are native functional-calculus quadratic forms, which makes
the law independent of the basis, including repeated eigenvalues.
Source: the normal spectral theorem; MMSUW 2026, Section 2.1.
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
open scoped Matrix NNReal ENNReal
open MeasureTheory
namespace Tengoku.Nlalib.NLAlib
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The atomic spectral law written in a specified unitary eigenbasis. Its mass
is the squared norm of `b`; in particular it is a probability law for unit `b`.-/
def diagonalSpectralLaw (U : Matrix.unitaryGroup n ℂ) (d : n → ℂ) (b : n → ℂ) : Measure ℂ :=
  ∑ i, (‖((U : Matrix n n ℂ)ᴴ *ᵥ b) i‖₊ ^ 2) • Measure.dirac (d i)

/-- Unitary coordinates preserve the squared norm appearing in the total mass.
@isnad1 id=eq.0h3v.s8.a6b4e100901a from=translated src=- shape=016e5650 vocab=bc385098
-/
theorem sum_norm_sq_unitary_coordinates (U : Matrix.unitaryGroup n ℂ) (b : n → ℂ) :
    ∑ i, ‖((U : Matrix n n ℂ)ᴴ *ᵥ b) i‖ ^ 2 = ‖WithLp.toLp 2 b‖ ^ 2 := by
  have h := quadForm_conjTranspose_mul_mul (1 : Matrix n n ℂ) (U : Matrix n n ℂ)ᴴ b
  have hUU : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := Unitary.coe_mul_star_self U
  rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_one, hUU] at h
  have hh := congrArg Complex.re h
  simp only [quadForm, Matrix.one_mulVec] at hh
  change RCLike.re (star b ⬝ᵥ b) =
    RCLike.re (star ((U : Matrix n n ℂ)ᴴ *ᵥ b) ⬝ᵥ ((U : Matrix n n ℂ)ᴴ *ᵥ b)) at hh
  rw [← norm_toLp_sq_eq_re_star_dotProduct, ← norm_toLp_sq_eq_re_star_dotProduct] at hh
  rw [hh]
  exact (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 ((U : Matrix n n ℂ)ᴴ *ᵥ b))).symm

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
