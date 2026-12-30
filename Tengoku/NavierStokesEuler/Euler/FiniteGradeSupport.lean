import Tengoku.NavierStokesEuler.Euler.FiniteGradeAlgebra

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-! Degree bounds and the exact shift caused by a fast derivative. -/

noncomputable section

namespace EulerFiniteGrades

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

omit [Module ℝ V] in
/--
@isnad1 id=eq.1h4v.s4.fbec51753ff9 from=translated src=- shape=15c2c7fb vocab=d95ed8f5
-/
@[simp] theorem truncate_of_le (M n : ℕ) (u : ℕ → V) (hn : n ≤ M) :
    truncate M u n = u n := ite_eq_left hn

omit [Module ℝ V] in
/--
@isnad1 id=eq.1h4v.s5.4f411c012463 from=translated src=- shape=333e25b9 vocab=bdbf1038
-/
@[simp] theorem truncate_of_gt (M n : ℕ) (u : ℕ → V) (hn : M < n) :
    truncate M u n = 0 := ite_eq_right (not_le.mpr hn)

/--
@isnad1 id=eq.2h5v.s6.8cf3eb195584 from=translated src=- shape=771fd306 vocab=e71694b2
-/
theorem evaluate_extend (M N : ℕ) (hMN : M ≤ N) (κ : ℝ) (u : ℕ → V)
    (hu : ∀ n, M < n → u n=0) : evaluate N κ u = evaluate M κ u := by
  have hz : ∑ n ∈ Ico (M+1) (N+1), κ^n • u n = 0 := by
    apply sum_eq_zero
    intro n hn
    rw [hu n (by have h := (mem_Ico.mp hn).1; omega), smul_zero]
  have h := sum_range_add_sum_Ico (fun n => κ^n • u n) (Nat.add_le_add_right hMN 1)
  rw [hz, add_zero] at h
  exact h.symm

/--
@isnad1 id=eq.0h4v.s5.d9293e3a83a5 from=translated src=- shape=67f9070b vocab=f7c87e9f
-/
theorem evaluate_truncate (M : ℕ) (κ : ℝ) (u : ℕ → V) :
    evaluate M κ (truncate M u) = evaluate M κ u := by
  apply sum_congr rfl
  intro n hn
  rw [truncate_of_le M n u (by have h := mem_range.mp hn; omega)]

/--
@isnad1 id=eq.1h5v.s5.07fd0d6720b7 from=translated src=- shape=ce5467c4 vocab=b85e439b
-/
theorem evaluate_truncate_extend (M N : ℕ) (hMN : M ≤ N) (κ : ℝ) (u : ℕ → V) :
    evaluate N κ (truncate M u) = evaluate M κ u :=
  (evaluate_extend M N hMN κ (truncate M u) (fun n hn => truncate_of_gt M n u hn)).trans
    (evaluate_truncate M κ u)

def shiftDown (M : ℕ) (u : ℕ → V) (n : ℕ) : V := truncate M u (n+1)

omit [Module ℝ V] in
/--
@isnad1 id=eq.1h4v.s5.9b7e713dbbf5 from=translated src=- shape=333e25b9 vocab=1201c6c3
-/
theorem shiftDown_above (M n : ℕ) (u : ℕ → V) (hn : M ≤ n) : shiftDown M u n = 0 :=
  truncate_of_gt M (n+1) u (by omega)

/--
@isnad1 id=eq.2h4v.s7.c31ee3e3017b from=translated src=- shape=8bd59a8e vocab=eaede846
-/
theorem inverse_evaluate_shiftDown (M : ℕ) (κ : ℝ) (hκ : κ ≠ 0)
    (u : ℕ → V) (hu : u 0=0) :
    κ⁻¹ • evaluate M κ u = evaluate M κ (shiftDown M u) := by
  rw [inverse_evaluate M κ hκ u hu, evaluate, sum_range_succ]
  rw [shiftDown_above M M u le_rfl, smul_zero, add_zero]
  apply sum_congr rfl
  intro n hn
  rw [shiftDown, truncate_of_le M (n+1) u (by have h := mem_range.mp hn; omega)]

/--
@isnad1 id=eq.3h5v.s7.554a34d7588d from=translated src=- shape=6d79d315 vocab=0fcb8d95
-/
theorem inverse_evaluate_shiftDown_extend (M N : ℕ) (hMN : M ≤ N)
    (κ : ℝ) (hκ : κ ≠ 0) (u : ℕ → V) (hu : u 0=0) :
    κ⁻¹ • evaluate M κ u = evaluate N κ (shiftDown M u) :=
  (inverse_evaluate_shiftDown M κ hκ u hu).trans
    (evaluate_extend M N hMN κ (shiftDown M u) (fun n hn => shiftDown_above M n u hn.le)).symm

end EulerFiniteGrades
