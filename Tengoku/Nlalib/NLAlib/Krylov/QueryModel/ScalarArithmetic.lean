import Tengoku.Nlalib.NLAlib.Matrix.Norms.Frobenius

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Unit-cost scalar expressions for query postprocessing

Previously computed scalar values and fixed coefficients are inputs. Each new
addition, subtraction, multiplication or conjugation costs one operation. The
expression tree records the actual finite computation, rather than attaching an
unrelated budget to an opaque output function.
-/
namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
namespace Tengoku.Nlalib.NLAlib

/-- A finite scalar computation with previously available values as inputs.-/
inductive ScalarProgram (K : Type*)
  | input (value : K)
  | add (left right : ScalarProgram K)
  | sub (left right : ScalarProgram K)
  | mul (left right : ScalarProgram K)
  | conjugate (arg : ScalarProgram K)

namespace ScalarProgram
variable {K : Type*}

/-- Evaluate the stated primitive scalar operations.-/
def run [Add K] [Sub K] [Mul K] [Star K] : ScalarProgram K → K
  | .input x => x
  | .add p q => p.run + q.run
  | .sub p q => p.run - q.run
  | .mul p q => p.run * q.run
  | .conjugate p => star p.run

/-- The number of primitive operations in a scalar expression.-/
def cost : ScalarProgram K → ℕ
  | .input _ => 0
  | .add p q | .sub p q | .mul p q => p.cost + q.cost + 1
  | .conjugate p => p.cost + 1

end ScalarProgram

/-- A literal finite inner product, with one conjugation, multiplication and
addition for each coordinate.-/
def innerProductScalarProgram {K : Type*} [Zero K] :
    {k : ℕ} → (Fin k → K) → (Fin k → K) → ScalarProgram K
  | 0, _, _ => .input 0
  | _k+1, x, y => .add (.mul (.conjugate (.input (x 0))) (.input (y 0)))
      (innerProductScalarProgram (Fin.tail x) (Fin.tail y))

/-- The finite scalar program evaluates to the native Hermitian pairing.
@isnad1 id=eq.0h4v.s6.0a568d9dd553 from=translated src=- shape=9f44f76f vocab=8c29996d
-/
theorem run_innerProductScalarProgram {K : Type*} [Ring K] [Star K]
    {k : ℕ} (x y : Fin k → K) :
    (innerProductScalarProgram x y).run = star x ⬝ᵥ y := by
  induction k with
  | zero => simp [innerProductScalarProgram, ScalarProgram.run, dotProduct]
  | succ k ih =>
    simp only [innerProductScalarProgram, ScalarProgram.run, ih, dotProduct, Pi.star_apply]
    rw [Fin.sum_univ_succ]
    rfl

/-- The native inner-product evaluation uses exactly three operations per coordinate.
@isnad1 id=eq.0h4v.s5.43268b0b655a from=translated src=- shape=7c614b6c vocab=a0cc2d5d
-/
theorem cost_innerProductScalarProgram {K : Type*} [Zero K] {k : ℕ} (x y : Fin k → K) :
    (innerProductScalarProgram x y).cost = 3*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [innerProductScalarProgram, ScalarProgram.cost, ih]; omega

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
