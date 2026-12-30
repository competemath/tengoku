import Tengoku.Nlalib.NLAlib.ForMathlib.Analysis.FourierCircle
import Tengoku.Seed.Algebra.BigOperators.Group.Finset.Sigma
import Tengoku.Seed.Algebra.BigOperators.Intervals
import Tengoku.Seed.Tactic.Ring

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Autocorrelations of finite Fourier sums

A finite character sum has nonnegative squared norm. Its real Fourier
coefficients are the finite autocorrelations of its real weights.
-/

noncomputable section
namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib 
open Complex Finset
open scoped ComplexConjugate

namespace Finset

/-- Reindex a strict finite triangle by its positive diagonal displacement.
@isnad1 id=eq.0h3v.s6.6a2b0476a9ce from=translated src=- shape=58e6da37 vocab=0bc3c066
-/
theorem sum_range_sum_range_eq_sum_displacements {A : Type*} [AddCommMonoid A]
    (f : ℕ → ℕ → A) (n : ℕ) :
    (∑ l ∈ range n, ∑ j ∈ range l, f j l) =
      ∑ d ∈ range n, ∑ j ∈ range (n - (d + 1)), f j (j + d + 1) := by
  classical
  rw [sum_sigma', sum_sigma']
  apply sum_bij (fun p _ => (⟨p.1 - p.2 - 1, p.2⟩ : (d : ℕ) × ℕ))
  · intro p hp
    simp only [mem_sigma, mem_range] at hp ⊢
    omega
  · intro p hp q hq he
    simp only [mem_sigma, mem_range] at hp hq
    have h1 := congrArg Sigma.fst he
    have h2 := congrArg Sigma.snd he
    change p.1 - p.2 - 1 = q.1 - q.2 - 1 at h1
    change p.2 = q.2 at h2
    have hfirst : p.1 = q.1 := by omega
    exact Sigma.ext hfirst (heq_of_eq h2)
  · intro q hq
    simp only [mem_sigma, mem_range] at hq
    refine ⟨⟨q.2 + q.1 + 1, q.2⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_range]
      omega
    · apply Sigma.ext
      · change q.2 + q.1 + 1 - q.2 - 1 = q.1
        omega
      · exact HEq.rfl
  · intro p hp
    simp only [mem_sigma, mem_range] at hp
    change f p.2 p.1 = f p.2 (p.2 + (p.1 - p.2 - 1) + 1)
    congr 1
    omega

end Finset

namespace Tengoku.Nlalib.NLAlib

open scoped Tengoku.Nlalib.NLAlib.TwoPi

set_option backward.isDefEq.respectTransparency false in
/-- The exact autocorrelation expansion of a finite Fourier sum with real weights.
@isnad1 id=eq.0h3v.s9.00265d5b4c07 from=translated src=- shape=44a5ad03 vocab=0c6bb253
-/
theorem normSq_sum_real_mul_fourier_eq_autocorrelation
    (v : ℕ → ℝ) (n : ℕ) (t : AddCircle (2 * Real.pi)) :
    Complex.normSq (∑ j ∈ range n, (v j : ℂ) * AddCircle.fourier (j : ℤ) t) =
      (∑ j ∈ range n, v j ^ 2) +
        2 * ∑ d ∈ range n, (∑ j ∈ range (n - (d + 1)), v j * v (j + d + 1)) *
          (AddCircle.fourier ((d + 1 : ℕ) : ℤ) t).re := by
  have htri (m : ℕ) :
      Complex.normSq (∑ j ∈ range m, (v j : ℂ) * AddCircle.fourier (j : ℤ) t) =
        (∑ j ∈ range m, v j ^ 2) +
          2 * ∑ l ∈ range m, ∑ j ∈ range l,
            v j * v l * (AddCircle.fourier ((l - j : ℕ) : ℤ) t).re := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, Complex.normSq_add, ih, Complex.normSq_mul,
        Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
        show ‖AddCircle.fourier (m : ℤ) t‖ = (1 : ℝ) from Circle.norm_coe _]
      have hc : ((∑ j ∈ range m, (v j : ℂ) * AddCircle.fourier (j : ℤ) t) *
          conj ((v m : ℂ) * AddCircle.fourier (m : ℤ) t)).re =
          ∑ j ∈ range m, v j * v m * (AddCircle.fourier ((m - j : ℕ) : ℤ) t).re := by
        rw [sum_mul, Complex.re_sum]
        apply sum_congr rfl
        intro j hj
        have he : (j : ℤ) + -(m : ℤ) = -((m - j : ℕ) : ℤ) := by
          have := mem_range.mp hj
          omega
        rw [map_mul, Complex.conj_ofReal, ← AddCircle.fourier_neg]
        have hr : (v j : ℂ) * AddCircle.fourier (j : ℤ) t * ((v m : ℂ) * AddCircle.fourier (-(m : ℤ)) t) =
            ((v j * v m : ℝ) : ℂ) *
              (AddCircle.fourier (j : ℤ) t * AddCircle.fourier (-(m : ℤ)) t) := by push_cast; ring
        rw [hr, ← AddCircle.fourier_add, he, AddCircle.fourier_neg, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, zero_mul, sub_zero]
      rw [hc, sum_range_succ, sum_range_succ]
      ring
  rw [htri, sum_range_sum_range_eq_sum_displacements]
  congr 2
  apply sum_congr rfl
  intro d _
  have he (j : ℕ) : j + d + 1 - j = d + 1 := by omega
  simp_rw [he, ← sum_mul]

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
