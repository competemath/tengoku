import Tengoku.Nlalib.NLAlib.Probability.Gaussian.Basic.ComplexUnitary
import Tengoku.Nlalib.NLAlib.Matrix.Norms.Core

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Normalized complex Gaussian vectors

Normalizing the actual circular Gaussian product gives the complex-sphere law.
The zero input is mapped to zero; it is a null event in positive dimension.
The law is supported on unit vectors and is invariant under every unitary.
The variance-one versus variance-two Gaussian convention has no effect on this
normalization. Source: the Gaussian construction of uniform sphere measure.
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped Matrix
namespace Tengoku.Nlalib.NLAlib
variable {n : Type*} [Fintype n]

/-- Radial normalization of a complex vector, with value zero at zero.-/
def normalizeComplexVector (z : n → ℂ) : n → ℂ := ‖WithLp.toLp 2 z‖⁻¹ • z

/-- Radial normalization is measurable, including its zero-input convention.
@isnad1 id=measurab.0h1v.s4.50b0eafc9709 from=translated src=- shape=ac3aec90 vocab=0d935cdf
-/
@[fun_prop] theorem measurable_normalizeComplexVector :
    Measurable (normalizeComplexVector : (n → ℂ) → n → ℂ) := by
  unfold normalizeComplexVector
  fun_prop

/-- The complex unit-sphere law, constructed from independent real/imaginary
standard Gaussian coordinates by radial normalization.-/
def complexSphereVector (n : Type*) [Fintype n] : Measure (n → ℂ) :=
  (circularComplexGaussianVector n).map normalizeComplexVector

/-- The actual Gaussian normalization has the sphere law by definition.
@isnad1 id=haslaw.0h1v.s5.973eb4804396 from=translated src=- shape=5c7f2bca vocab=5a20d357
-/
theorem hasLaw_normalizeComplexVector_circularComplexGaussianVector :
    HasLaw (normalizeComplexVector : (n → ℂ) → n → ℂ)
      (complexSphereVector n) (circularComplexGaussianVector n) :=
  ⟨measurable_normalizeComplexVector.aemeasurable, rfl⟩

/-- A nonzero input normalizes to a unit vector.
@isnad1 id=eq.1h2v.s6.3e8f32e7d590 from=translated src=- shape=85f07822 vocab=f66f473f
-/
theorem norm_normalizeComplexVector {z : n → ℂ} (hz : z ≠ 0) :
    ‖WithLp.toLp 2 (normalizeComplexVector z)‖ = 1 := by
  have hn : ‖WithLp.toLp 2 z‖ ≠ 0 := by
    intro he
    exact hz ((WithLp.toLp_eq_zero 2).mp (norm_eq_zero.mp he))
  change ‖(‖WithLp.toLp 2 z‖⁻¹ : ℝ) • WithLp.toLp 2 z‖ = 1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]

variable [DecidableEq n]

/-- Unitary changes of coordinates preserve the Euclidean normalization.
@isnad1 id=eq.1h3v.s6.53520a1a78ed from=translated src=- shape=3cae9e81 vocab=72b901ed
-/
theorem normalizeComplexVector_mulVec {U : Matrix n n ℂ} (hU : HasOrthonormalCols U)
    (z : n → ℂ) :
    normalizeComplexVector (U *ᵥ z) = U *ᵥ normalizeComplexVector z := by
  have hn : ‖WithLp.toLp 2 (U *ᵥ z)‖ = ‖WithLp.toLp 2 z‖ :=
    hU.toLinearIsometry.norm_map (WithLp.toLp 2 z)
  rw [normalizeComplexVector, hn, normalizeComplexVector, Matrix.mulVec_smul]

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
