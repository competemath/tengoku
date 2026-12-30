import Tengoku
import Tengoku.MerelyTrue.MerelyTrue.Landau.Defs
import Tengoku.MerelyTrue.MerelyTrue.Landau.TorusDefs
import Tengoku.MerelyTrue.MerelyTrue.Landau.TorusInstance
namespace Tengoku.MerelyTrue end Tengoku.MerelyTrue open Tengoku.MerelyTrue
open ContinuousLinearMap Real Set VML

-- ============================================================================
-- Derivation of Logarithmic Growth from Polynomial Score Bound via MVT
-- ============================================================================

/--
@isnad1 id=le.2h2v.s9.3bc56fbd47a1 from=translated src=- shape=70e3271a vocab=01c2eec3
-/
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

/--
@isnad1 id=le.3h4v.s9.45c662548647 from=translated src=- shape=edc8affd vocab=2d17c30b
-/
lemma _root_.Tengoku.MerelyTrue.mvt_test (g : (Fin 3 → ℝ) → ℝ) (hg_diff : Differentiable ℝ g) 
    (Cg : ℝ) (Kg : ℕ) (hCg : 0 ≤ Cg)
    (bound : ∀ v, ‖fderiv ℝ g v‖ ≤ Cg * (1 + ‖v‖)^Kg) :
    ∀ v, |g v| ≤ |g 0| + Cg * (1 + ‖v‖)^(Kg + 1) := by
  intro v
  have H : ‖g v - g 0‖ ≤ Cg * (1 + ‖v‖)^Kg * ‖v - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := segment ℝ 0 v) ?_ ?_ ?_ ?_ ?_
    · intro x _
      exact hg_diff x
    · intro x hx
      have hw : ‖x‖ ≤ ‖v‖ := by
        rw [segment_eq_image] at hx
        rcases hx with ⟨t, ht, rfl⟩
        simp only [smul_zero, zero_add]
        calc ‖t • v‖ = |t| * ‖v‖ := norm_smul t v
             _ = t * ‖v‖ := by rw [abs_of_nonneg ht.1]
             _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)
             _ = ‖v‖ := one_mul ‖v‖
      have hb := bound x
      calc ‖fderiv ℝ g x‖ ≤ Cg * (1 + ‖x‖)^Kg := hb
           _ ≤ Cg * (1 + ‖v‖)^Kg := by gcongr
    · exact convex_segment 0 v
    · exact left_mem_segment ℝ 0 v
    · exact right_mem_segment ℝ 0 v
  have h_norm_g : |g v - g 0| = ‖g v - g 0‖ := by rfl
  rw [← h_norm_g] at H
  have h_norm_v : ‖v - 0‖ = ‖v‖ := by simp
  rw [h_norm_v] at H
  have h1 : |g v| - |g 0| ≤ |g v - g 0| := abs_sub_abs_le_abs_sub (g v) (g 0)
  calc |g v| ≤ |g 0| + |g v - g 0| := by linarith
       _ ≤ |g 0| + Cg * (1 + ‖v‖)^Kg * ‖v‖ := by linarith
       _ ≤ |g 0| + Cg * (1 + ‖v‖)^Kg * (1 + ‖v‖) := by
         have hA : 0 ≤ Cg * (1 + ‖v‖) ^ Kg :=
           mul_nonneg hCg (pow_nonneg (by positivity) _)
         gcongr
         exact le_add_of_nonneg_left zero_le_one
       _ = |g 0| + Cg * (1 + ‖v‖)^(Kg + 1) := by ring
-- Tengoku: root names of this library moved to Tengoku.MerelyTrue so they do not collide with other libraries (generated)
