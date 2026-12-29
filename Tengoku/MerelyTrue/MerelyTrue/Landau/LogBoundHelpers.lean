import Tengoku
import Tengoku.MerelyTrue.MerelyTrue.Landau.Defs
import Tengoku.MerelyTrue.MerelyTrue.Landau.TorusDefs
import Tengoku.MerelyTrue.MerelyTrue.Landau.TorusInstance
attribute [local instance] instFactLtRealOfNat_tengoku

namespace Tengoku.MerelyTrue end Tengoku.MerelyTrue open Tengoku.MerelyTrue
open ContinuousLinearMap Real Set VML

-- ============================================================================
-- Derivation of Logarithmic Growth from Polynomial Score Bound via MVT
-- ============================================================================

lemma _root_.Tengoku.MerelyTrue.op_norm_bound_from_basis (L : (Fin 3 → ℝ) →L[ℝ] ℝ) {C : ℝ}
    (hC : 0 ≤ C)
    (bound : ∀ i : Fin 3, ‖L (Pi.single i 1 : Fin 3 → ℝ)‖ ≤ C) :
    ‖L‖ ≤ 3 * C := by
  apply ContinuousLinearMap.opNorm_le_bound
  · positivity
  · intro x
    have hx : x = ∑ i : Fin 3, x i • (Pi.single i 1 : Fin 3 → ℝ) := by
      ext j
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hneq
        simp [Pi.single_eq_of_ne hneq.symm]
      · intro hj; exfalso; exact hj (Finset.mem_univ j)
    have eq1 : L x = ∑ i : Fin 3, x i * L (Pi.single i 1 : Fin 3 → ℝ) := by
      calc L x = L (∑ i : Fin 3, x i • (Pi.single i 1 : Fin 3 → ℝ)) := by conv_lhs => rw [hx]
           _ = ∑ i : Fin 3, L (x i • (Pi.single i 1 : Fin 3 → ℝ)) := by rw [map_sum]
           _ = ∑ i : Fin 3, x i * L (Pi.single i 1 : Fin 3 → ℝ) := by
             congr 1; ext i
             rw [L.map_smul, smul_eq_mul]
    rw [eq1]
    calc ‖∑ i : Fin 3, x i * L (Pi.single i 1 : Fin 3 → ℝ)‖ ≤ ∑ i : Fin 3, ‖x i * L (Pi.single i 1 : Fin 3 → ℝ)‖ := norm_sum_le _ _
         _ = ∑ i : Fin 3, ‖x i‖ * ‖L (Pi.single i 1 : Fin 3 → ℝ)‖ := by simp_rw [norm_mul]
         _ ≤ ∑ i : Fin 3, ‖x‖ * C := by
           apply Finset.sum_le_sum
           intro i _
           apply mul_le_mul
           · exact norm_le_pi_norm x i
           · exact bound i
           · positivity
           · positivity
         _ = 3 * (‖x‖ * C) := by simp
         _ = 3 * C * ‖x‖ := by ring
-- Tengoku: root names of this library moved to Tengoku.MerelyTrue so they do not collide with other libraries (generated)
