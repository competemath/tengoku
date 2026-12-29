import Tengoku.MerelyTrue.MerelyTrue.Landau.Defs
import Tengoku

/-!
# Iterated Derivative Helpers

Bounds on iterated derivatives of continuous linear maps and quadratic forms,
used in the Schwartz decay proof for the equilibrium Maxwellian.
-/

open Matrix Finset BigOperators Real MeasureTheory

noncomputable section

namespace VML

-- ============================================================================
-- Iterated derivative helpers for continuous linear maps
-- ============================================================================

/-- The iterated derivative of a continuous linear map vanishes at order ≥ 2.-/
lemma iteratedFDeriv_clm_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E →L[𝕜] F) (n : ℕ) (hn : 2 ≤ n) (x : E) :
    iteratedFDeriv 𝕜 n f x = 0 := by
  rw [show n = (n - 1) + 1 from by omega, iteratedFDeriv_succ_eq_comp_right]
  simp only [Function.comp, show (fun y => fderiv 𝕜 (↑f) y) = fun _ => (f : E →L[𝕜] F) from
    funext fun y => f.hasFDerivAt.fderiv]
  rw [iteratedFDeriv_const_of_ne (by omega : n - 1 ≠ 0)]
  simp [LinearIsometryEquiv.map_zero]

/-- The norm of the first iterated derivative of a CLM equals the operator norm.-/
lemma norm_iteratedFDeriv_one_clm {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E →L[𝕜] F) (x : E) :
    ‖iteratedFDeriv 𝕜 1 f x‖ = ‖f‖ := by
  rw [show (1:ℕ) = 0 + 1 from rfl, iteratedFDeriv_succ_eq_comp_right]
  simp only [Function.comp, show (fun y => fderiv 𝕜 (↑f) y) = fun _ => (f : E →L[𝕜] F) from
    funext fun y => f.hasFDerivAt.fderiv, iteratedFDeriv_zero_eq_comp,
    LinearIsometryEquiv.norm_map]

/-- `‖fderiv f v‖ = ‖iteratedFDeriv 1 f v‖`. Converts between the ContinuousLinearMap
    norm and the ContinuousMultilinearMap norm at order 1.-/
lemma norm_fderiv_eq_iteratedFDeriv_one {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E → F) (v : E) :
    ‖fderiv 𝕜 f v‖ = ‖iteratedFDeriv 𝕜 1 f v‖ := by
  rw [← norm_iteratedFDeriv_zero (𝕜 := 𝕜) (f := fderiv 𝕜 f), norm_iteratedFDeriv_fderiv]

-- ============================================================================
-- Polynomial/quadratic iterated derivative bounds
-- ============================================================================

end VML
