import Tengoku.Nlalib.NLAlib.Polynomial.FunctionApproximation.ChebyshevTensor

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-! # Polynomial form of the normalized Chebyshev basis

The function used in the tensor moment estimates is evaluated from this actual
polynomial, which can also be applied to matrices by polynomial functional calculus.
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
open Polynomial
namespace Tengoku.Nlalib.NLAlib

/-- The polynomial underlying the native normalized Chebyshev function.-/
def normalizedChebyshevPolynomial (j : ℕ) : ℝ[X] :=
  C (normalizedChebyshevWeight j) * Chebyshev.T ℝ (j : ℤ)

/-- Evaluation recovers the native normalized Chebyshev function.
@isnad1 id=eq.0h2v.s3.a07875a7b071 from=translated src=- shape=275493bf vocab=ea4b491e
-/
@[simp] theorem eval_normalizedChebyshevPolynomial (j : ℕ) (x : ℝ) :
    (normalizedChebyshevPolynomial j).eval x = normalizedChebyshev j x := by
  simp [normalizedChebyshevPolynomial, normalizedChebyshev]

/-- Complex evaluation on the real line retains exactly the real normalization.
@isnad1 id=eq.0h2v.s4.58268916e5e7 from=translated src=- shape=de958dc7 vocab=c07bb888
-/
@[simp] theorem eval_map_normalizedChebyshevPolynomial (j : ℕ) (x : ℝ) :
    ((normalizedChebyshevPolynomial j).map Complex.ofRealHom).eval (x : ℂ) =
      (normalizedChebyshev j x : ℂ) := by
  rw [show (x : ℂ) = Complex.ofRealHom x from rfl, eval_map_apply,
    eval_normalizedChebyshevPolynomial]
  rfl

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
