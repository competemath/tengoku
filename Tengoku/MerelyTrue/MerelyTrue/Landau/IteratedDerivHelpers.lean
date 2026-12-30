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

/-- The iterated derivative of a continuous linear map vanishes at order ≥ 2.
@isnad1 id=eq.1h6v.s9.abd1358cf0d3 from=translated src=- shape=34dcd10e vocab=3811bae0
-/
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

/-- The norm of the first iterated derivative of a CLM equals the operator norm.
@isnad1 id=eq.0h5v.s9.99cc48364165 from=translated src=- shape=fe4b2473 vocab=a1f57332
-/
lemma norm_iteratedFDeriv_one_clm {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E →L[𝕜] F) (x : E) :
    ‖iteratedFDeriv 𝕜 1 f x‖ = ‖f‖ := by
  rw [show (1:ℕ) = 0 + 1 from rfl, iteratedFDeriv_succ_eq_comp_right]
  simp only [Function.comp, show (fun y => fderiv 𝕜 (↑f) y) = fun _ => (f : E →L[𝕜] F) from
    funext fun y => f.hasFDerivAt.fderiv, iteratedFDeriv_zero_eq_comp,
    LinearIsometryEquiv.norm_map]

/-- `‖fderiv f v‖ = ‖iteratedFDeriv 1 f v‖`. Converts between the ContinuousLinearMap
    norm and the ContinuousMultilinearMap norm at order 1.
@isnad1 id=eq.0h5v.s8.2288081e0633 from=translated src=- shape=456331c7 vocab=b57d1939
-/
lemma norm_fderiv_eq_iteratedFDeriv_one {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E → F) (v : E) :
    ‖fderiv 𝕜 f v‖ = ‖iteratedFDeriv 𝕜 1 f v‖ := by
  rw [← norm_iteratedFDeriv_zero (𝕜 := 𝕜) (f := fderiv 𝕜 f), norm_iteratedFDeriv_fderiv]

-- ============================================================================
-- Polynomial/quadratic iterated derivative bounds
-- ============================================================================

/-- For `Fin 3 → ℝ` with sup norm: ‖v‖² ≤ normSq v = ∑ vᵢ².
@isnad1 id=le.0h1v.s6.ff207d6207a1 from=translated src=- shape=d8b93544 vocab=081f8e60
-/
lemma norm_sq_le_normSq (v : Fin 3 → ℝ) : ‖v‖ ^ 2 ≤ normSq v := by
  unfold normSq dotProduct; simp only [Fin.sum_univ_three]
  obtain ⟨j, _, hj⟩ := (Finset.univ (α := Fin 3)).exists_max_image
    (fun i => ‖v i‖) ⟨0, Finset.mem_univ _⟩
  have hj_eq : ‖v‖ = ‖v j‖ :=
    le_antisymm
      (pi_norm_le_iff_of_nonneg (norm_nonneg (v j)) |>.mpr
        (fun i => hj i (Finset.mem_univ i)))
      (norm_le_pi_norm v j)
  calc ‖v‖ ^ 2 = ‖v j‖ ^ 2 := by rw [hj_eq]
    _ = |v j| ^ 2 := by rw [Real.norm_eq_abs]
    _ = v j * v j := by rw [sq_abs]; ring
    _ ≤ ∑ i : Fin 3, v i * v i :=
        Finset.single_le_sum (fun i _ => mul_self_nonneg (v i)) (Finset.mem_univ j)
    _ = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by simp [Fin.sum_univ_three]

end VML
