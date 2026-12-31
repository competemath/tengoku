import Tengoku.Nlalib.NLAlib.Estimation.Reconstruction.NormalSpectralDensity
import Tengoku.Nlalib.NLAlib.Matrix.Spectral.NormalScaling
import Tengoku.Nlalib.NLAlib.Matrix.Norms.RealScaling
import Tengoku.Nlalib.NLAlib.Krylov.QueryModel.OracleAdapter

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Supplied physical scales in normal spectral-density queries

Removing the known scale acts only on oracle responses. The final law is dilated
in the complex plane, and native empirical eigenvalue laws scale identically.
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Real
open scoped Matrix
namespace Tengoku.Nlalib.NLAlib
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Normalize the response to each primitive matrix or adjoint query.-/
theorem matrixAdjointOracle_real_smul (A : Matrix n n ℂ) (S : ℝ) :
    matrixAdjointOracle (S•A) = (fun v : n → ℂ => S•v) ∘ matrixAdjointOracle A := by
  funext q
  rcases q with ⟨imaginary,x⟩
  cases imaginary <;> simp [matrixAdjointOracle, Matrix.conjTranspose_smul, Matrix.smul_mulVec]

/-- The physical-scale strategy, chosen from `S,b,M` before the oracle is given.-/
def normalScaledSpectralDensityProgram (S : ℝ) (b : n → ℂ) (M : ℕ) :
    QueryProgram (Bool × (n → ℂ)) (n → ℂ) (Measure ℂ)
      (hermitianPartChebyshevCost M+hermitianPartChebyshevCost M) :=
  ((normalSpectralDensityProgram b M).adaptResponses (fun v => S⁻¹•v)).map
    (fun μ => μ.map (fun z => S•z))

omit [DecidableEq n] in
/-- The native strategy on the supplied matrix is exactly the normalized
strategy followed by physical dilation. Its primitive query count is unchanged.-/
theorem run_normalScaledSpectralDensityProgram (A : Matrix n n ℂ) (S : ℝ)
    (b : n → ℂ) (M : ℕ) :
    (normalScaledSpectralDensityProgram S b M).run (matrixAdjointOracle A) =
      (((normalSpectralDensityProgram b M).run (matrixAdjointOracle (S⁻¹•A))).map
        (fun z => S•z)) := by
  rw [normalScaledSpectralDensityProgram, QueryProgram.run_map, QueryProgram.run_adaptResponses,
    ← matrixAdjointOracle_real_smul]

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
