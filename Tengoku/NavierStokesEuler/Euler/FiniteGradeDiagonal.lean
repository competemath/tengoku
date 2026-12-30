import Tengoku.NavierStokesEuler.Euler.FiniteGradeAlgebra
import Tengoku.Seed.Algebra.BigOperators.NatAntidiagonal

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-! The finite residual convolution is exactly the source's sum over i+j=n. -/

noncomputable section

namespace EulerFiniteGrades

open Finset Finset.HasAntidiagonal

variable {V W Q : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Q] [Module ℝ Q]

/--
@isnad1 id=eq.1h2v.s6.012337b47670 from=translated src=- shape=9576d476 vocab=68248a2c
-/
theorem bounded_pairs_eq_antidiagonal (M n : ℕ) (hn : n ≤ M) :
    ((range (M+1)) ×ˢ (range (M+1))).filter (fun ij => ij.1+ij.2=n) = antidiagonal n := by
  ext ij
  simp only [mem_filter, mem_product, mem_range, mem_antidiagonal]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨by omega, by omega⟩, h⟩

/--
@isnad1 id=eq.1h8v.s8.f865b8523e44 from=translated src=- shape=bb8657fd vocab=23f5e86c
-/
theorem convolution_eq_antidiagonal (M n : ℕ) (hn : n ≤ M)
    (B : V →ₗ[ℝ] W →ₗ[ℝ] Q) (u : ℕ → V) (v : ℕ → W) :
    convolution M B u v n = ∑ ij ∈ antidiagonal n, B (u ij.1) (v ij.2) := by
  rw [← bounded_pairs_eq_antidiagonal M n hn]
  simp only [sum_filter, sum_product, convolution]

/--
@isnad1 id=eq.1h8v.s8.e8e54fce7d71 from=translated src=- shape=9bc30a82 vocab=2cebf8db
-/
theorem convolution_eq_range (M n : ℕ) (hn : n ≤ M)
    (B : V →ₗ[ℝ] W →ₗ[ℝ] Q) (u : ℕ → V) (v : ℕ → W) :
    convolution M B u v n = ∑ i ∈ range (n+1), B (u i) (v (n-i)) := by
  rw [convolution_eq_antidiagonal M n hn]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => B (u i) (v j)) n

/-- No coefficient above the target grade enters its slow convolution.
@isnad1 id=eq.3h10v.s7.02fad36aa5ec from=translated src=- shape=e57abe3c vocab=b864819d
-/
theorem convolution_congr_below (M n : ℕ) (hn : n ≤ M)
    (B : V →ₗ[ℝ] W →ₗ[ℝ] Q) (u u' : ℕ → V) (v v' : ℕ → W)
    (hu : ∀ i ≤ n, u i=u' i) (hv : ∀ i ≤ n, v i=v' i) :
    convolution M B u v n = convolution M B u' v' n := by
  rw [convolution_eq_range M n hn, convolution_eq_range M n hn]
  apply sum_congr rfl
  intro i hi
  rw [hu i (by have h := mem_range.mp hi; omega), hv (n-i) (Nat.sub_le n i)]

end EulerFiniteGrades
