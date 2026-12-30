import Tengoku.Nlalib.NLAlib.Polynomial.FunctionApproximation.JacksonTensorApproximation
import Tengoku.Seed.Analysis.Real.Pi.Bounds

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Uniform bounds for normalized Chebyshev basis functions

The unnormalized Chebyshev measure has mass `π`, so every normalized basis
function has absolute value at most one on its approximation interval.
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
open Real Polynomial Finset
namespace Tengoku.Nlalib.NLAlib

/-- Normalized Chebyshev weights lie in the unit interval.-/
theorem normalizedChebyshevWeight_mem_Icc (j : ℕ) :
    normalizedChebyshevWeight j ∈ Set.Icc (0 : ℝ) 1 := by
  have hnon : 0 ≤ normalizedChebyshevWeight j := sqrt_nonneg _
  refine ⟨hnon,?_⟩
  have hs : normalizedChebyshevWeight j ^ 2 ≤ 1 := by
    rw [normalizedChebyshevWeight_sq]
    apply (div_le_one pi_pos).mpr
    split_ifs <;> linarith [pi_gt_three]
  nlinarith

/-- Every normalized basis function is bounded on the exact closed interval.-/
theorem abs_normalizedChebyshev_le_one (j : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |normalizedChebyshev j x| ≤ 1 := by
  rw [normalizedChebyshev,abs_mul,abs_of_nonneg (normalizedChebyshevWeight_mem_Icc j).1]
  exact (mul_le_mul (normalizedChebyshevWeight_mem_Icc j).2
    (Chebyshev.abs_eval_T_real_le_one _ (abs_le.mpr hx)) (abs_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (by norm_num)

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
