import Tengoku.Nlalib.NLAlib.Estimation.Reconstruction.NormalSpectralScaling
import Tengoku.Nlalib.NLAlib.Estimation.Reconstruction.NormalSpectralQuadrature

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Positive finite normal spectral estimates at the physical scale

The same primitive query strategy can return the finite positive Gauss grid
law. Physical dilation preserves its atom count and scales transport error.
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Matrix
namespace Tengoku.Nlalib.NLAlib
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Return the actual finite positive readout at the supplied physical scale.-/
def normalScaledSpectralQuadratureProgram (S : ℝ) (b : n → ℂ) (M : ℕ) :
    QueryProgram (Bool × (n → ℂ)) (n → ℂ) (Measure ℂ)
      (hermitianPartChebyshevCost M+hermitianPartChebyshevCost M) :=
  ((normalSpectralQuadratureProgram b M).adaptResponses (fun v => S⁻¹•v)).map
    (fun μ => μ.map (fun z => S•z))

omit [DecidableEq n] in
/-- Physical quadrature removes the known scale from each primitive response.
@isnad1 id=eq.0h5v.s7.d4897a19cb3c from=translated src=- shape=c1ecc264 vocab=44a39cce
-/
theorem run_normalScaledSpectralQuadratureProgram (A : Matrix n n ℂ) (S : ℝ)
    (b : n → ℂ) (M : ℕ) :
    (normalScaledSpectralQuadratureProgram S b M).run (matrixAdjointOracle A) =
      (((normalSpectralQuadratureProgram b M).run (matrixAdjointOracle (S⁻¹•A))).map
        (fun z => S•z)) := by
  rw [normalScaledSpectralQuadratureProgram, QueryProgram.run_map, QueryProgram.run_adaptResponses,
    ← matrixAdjointOracle_real_smul]

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
