import Tengoku.NavierStokesEuler.NavierStokes.ClosedIntervalCk
import Tengoku.Seed.Analysis.Calculus.ContDiff.Bounds
import Tengoku.Seed.Analysis.Normed.Operator.Bilinear
import Tengoku.Seed.Data.Nat.Choose.Sum

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

noncomputable section

namespace NavierStokes.ClosedIntervalCk

open Set
open scoped Topology ContDiff BigOperators

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- A bounded bilinear map acts on actual finite differentiability spaces pointwise.-/
def postBilinear {k : ℕ} (A : E →L[ℝ] F →L[ℝ] G) (u : CK (E := E) k) (v : CK (E := F) k) :
    CK (E := G) k :=
  ofContDiffOn (fun η => A (extend (value k u) η) (extend (value k v) η))
    ((A.contDiff.comp_contDiffOn (contDiffOn u)).clm_apply (contDiffOn v))

/--
@isnad1 id=eq.0h8v.s11.6abe3c2b247c from=translated src=- shape=c4595d96 vocab=471ddf7b
-/
@[simp] theorem postBilinear_value {k : ℕ} (A : E →L[ℝ] F →L[ℝ] G)
    (u : CK (E := E) k) (v : CK (E := F) k) (x : I) :
    value k (postBilinear A u v) x = A (value k u x) (value k v x) := by
  change A (extend (value k u) x) (extend (value k v) x) = _
  rw [extend_apply, extend_apply]

/--
@isnad1 id=le.0h7v.s9.edda6536cff5 from=translated src=- shape=b703a7b1 vocab=812abb4a
-/
theorem norm_postBilinear_le {k : ℕ} (A : E →L[ℝ] F →L[ℝ] G)
    (u : CK (E := E) k) (v : CK (E := F) k) :
    ‖postBilinear A u v‖ ≤ ‖A‖*(2:ℝ)^k*‖u‖*‖v‖ := by
  apply (norm_ofContDiffOn_le_iff _ _ (by positivity)).mpr
  intro n hn x
  have hb := A.norm_iteratedFDerivWithin_le_of_bilinear (contDiffOn u) (contDiffOn v)
    uniqueDiff x.property (by exact_mod_cast hn : (n : ℕ∞ω) ≤ k)
  simp only [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] at hb
  have hu (i : ℕ) (hi : i ≤ k) := (norm_le_iff u (norm_nonneg u)).mp le_rfl i hi x
  have hv (i : ℕ) (hi : i ≤ k) := (norm_le_iff v (norm_nonneg v)).mp le_rfl i hi x
  refine hb.trans ?_
  have hs : (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
      ‖iteratedDerivWithin i (extend (value k u)) I x‖ *
      ‖iteratedDerivWithin (n-i) (extend (value k v)) I x‖) ≤ (2:ℝ)^k*‖u‖*‖v‖ := by
    calc
      _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*‖u‖*‖v‖ := by
        apply Finset.sum_le_sum
        intro i hi
        have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hu i (hin.trans hn)) (Nat.cast_nonneg _))
          (hv (n-i) ((Nat.sub_le _ _).trans hn)) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
      _ = (2:ℝ)^n*‖u‖*‖v‖ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose n
      _ ≤ (2:ℝ)^k*‖u‖*‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hn) (norm_nonneg _)) (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left hs (norm_nonneg A)).trans_eq (by ring)

def bilinearLinear (k : ℕ) (A : E →L[ℝ] F →L[ℝ] G) :
    CK (E := E) k →ₗ[ℝ] CK (E := F) k →ₗ[ℝ] CK (E := G) k where
  toFun u := {
    toFun := postBilinear A u
    map_add' v w := by
      apply value_injective k
      ext x
      simp only [postBilinear_value, map_add, add_apply]
    map_smul' c v := by
      apply value_injective k
      ext x
      simp only [postBilinear_value, map_smul, smul_apply, RingHom.id_apply] }
  map_add' u v := by
    apply LinearMap.ext
    intro w
    apply value_injective k
    ext x
    change value k (postBilinear A (u+v) w) x = value k (postBilinear A u w + postBilinear A v w) x
    simp only [postBilinear_value, map_add, add_apply, add_apply]
  map_smul' c u := by
    apply LinearMap.ext
    intro v
    apply value_injective k
    ext x
    change value k (postBilinear A (c • u) v) x = value k (c • postBilinear A u v) x
    simp only [postBilinear_value, map_smul, smul_apply, smul_apply]

def bilinear (k : ℕ) (A : E →L[ℝ] F →L[ℝ] G) :
    CK (E := E) k →L[ℝ] CK (E := F) k →L[ℝ] CK (E := G) k :=
  LinearMap.mkContinuous₂ (E := CK (E := E) k) (F := CK (E := F) k)
    (G := CK (E := G) k) (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (bilinearLinear k A) (‖A‖*(2:ℝ)^k)
    (fun u v => norm_postBilinear_le A u v)

/--
@isnad1 id=eq.0h7v.s11.2cf312935a49 from=translated src=- shape=cf46f45a vocab=95a178e3
-/
@[simp] theorem bilinear_apply (k : ℕ) (A : E →L[ℝ] F →L[ℝ] G)
    (u : CK (E := E) k) (v : CK (E := F) k) : bilinear k A u v = postBilinear A u v := rfl

/-- Multiplication by an actual matrix-valued coefficient on `C^k`.-/
def coefficientOperator (k : ℕ) (B : ℝ → E →L[ℝ] F) (hB : ContDiffOn ℝ k B I) :
    CK (E := E) k →L[ℝ] CK (E := F) k :=
  bilinear k (ContinuousLinearMap.apply ℝ F).flip (ofContDiffOn B hB)

/--
@isnad1 id=eq.1h6v.s10.77129b36c61f from=translated src=- shape=11e2b5b8 vocab=90ebcccd
-/
@[simp] theorem coefficientOperator_value (k : ℕ) (B : ℝ → E →L[ℝ] F)
    (hB : ContDiffOn ℝ k B I) (f : CK (E := E) k) (x : I) :
    value k (coefficientOperator k B hB f) x = B x (value k f x) := by
  rw [coefficientOperator, bilinear_apply, postBilinear_value, ofContDiffOn_value]
  rfl

/-- The actual bilinear coefficient family acts on the same `C^k` space.-/
def quadraticOperator (k : ℕ) (A : ℝ → E →L[ℝ] F →L[ℝ] G)
    (hA : ContDiffOn ℝ k A I) : CK (E := E) k →L[ℝ] CK (E := F) k →L[ℝ] CK (E := G) k :=
  (bilinear k (ContinuousLinearMap.apply ℝ G).flip).comp (coefficientOperator k A hA)

/--
@isnad1 id=eq.1h8v.s12.b2ab53c71d93 from=translated src=- shape=f201896a vocab=4391d27a
-/
@[simp] theorem quadraticOperator_value (k : ℕ) (A : ℝ → E →L[ℝ] F →L[ℝ] G)
    (hA : ContDiffOn ℝ k A I) (f : CK (E := E) k) (g : CK (E := F) k) (x : I) :
    value k (quadraticOperator k A hA f g) x = A x (value k f x) (value k g x) := by
  change value k (bilinear k (ContinuousLinearMap.apply ℝ G).flip (coefficientOperator k A hA f) g) x = _
  rw [bilinear_apply, postBilinear_value, coefficientOperator_value]
  rfl

/--
@isnad1 id=eq.2h6v.s10.dcb528f8980e from=translated src=- shape=a738c514 vocab=2d80083d
-/
@[simp] theorem lower_coefficientOperator {k l : ℕ} (h : l ≤ k)
    (B : ℝ → E →L[ℝ] F) (hB : ContDiffOn ℝ k B I) (f : CK (E := E) k) :
    lower h (coefficientOperator k B hB f) =
      coefficientOperator l B (hB.of_le (by exact_mod_cast h)) (lower h f) := by
  apply value_injective l
  apply ContinuousMap.ext
  intro x
  simp only [lower_apply, lowerValue_value, coefficientOperator_value]

/--
@isnad1 id=eq.2h8v.s12.1c9b41f60d7d from=translated src=- shape=70416a61 vocab=dbda2c53
-/
@[simp] theorem lower_quadraticOperator {k l : ℕ} (h : l ≤ k)
    (A : ℝ → E →L[ℝ] F →L[ℝ] G) (hA : ContDiffOn ℝ k A I)
    (f : CK (E := E) k) (g : CK (E := F) k) :
    lower h (quadraticOperator k A hA f g) =
      quadraticOperator l A (hA.of_le (by exact_mod_cast h)) (lower h f) (lower h g) := by
  apply value_injective l
  apply ContinuousMap.ext
  intro x
  simp only [lower_apply, lowerValue_value, quadraticOperator_value]

/-- Constant functions identify the order-zero operator norm with the pointwise one.-/
def constant (k : ℕ) (a : E) : CK (E := E) k :=
  ofContDiffOn (fun _ => a) contDiffOn_const

/--
@isnad1 id=eq.0h4v.s9.28696f0c9777 from=translated src=- shape=780a8cb0 vocab=2b97dbdb
-/
@[simp] theorem constant_value (k : ℕ) (a : E) (x : I) : value k (constant k a) x = a := rfl

end NavierStokes.ClosedIntervalCk
