import Tengoku.NavierStokesEuler.Euler.GevreyGeneratingDerivatives
import Tengoku.Seed.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-! Finite-order small-flow estimates.  The only evolution input is the
literal integral (or, in the final theorem, differential) equation for
the actual spatial derivatives.  The nonlinear majorant is derived here
from Faà di Bruno; no bound on the flow derivatives is assumed. -/

noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff Interval

namespace EulerGevreyFlowFinite

open EulerGevreyGeneratingComposition EulerGevreyGeneratingDerivatives
  EulerGevreyFlowBootstrap

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem derivativeSum_continuousOn (f : ℝ → E → F) (N : ℕ) (z T : ℝ) (x : E)
    (hc : ∀ n ∈ Finset.Icc 1 N,
      ContinuousOn (fun t => iteratedFDeriv ℝ n (f t) x) (Icc 0 T)) :
    ContinuousOn (fun t => derivativeSum (f t) N z x) (Icc 0 T) := by
  unfold derivativeSum generatingSum normalizedJet ftaylorSeries
  exact continuousOn_finsetSum _ fun n hn => ((hc n hn).norm.div_const _).mul_const _

theorem derivativeSum_zero (N : ℕ) (z : ℝ) (x : E) :
    derivativeSum (0 : E → F) N z x = 0 := by
  simp [derivativeSum, generatingSum, normalizedJet, ftaylorSeries, iteratedFDeriv_zero]

theorem derivative_term_le_sum (f : E → F) (N n : ℕ) (z : ℝ) (x : E)
    (hn : n ∈ Finset.Icc 1 N) (hz : 0 ≤ z) :
    ‖iteratedFDeriv ℝ n f x‖/(n.factorial : ℝ)^2*z^n ≤ derivativeSum f N z x := by
  unfold derivativeSum generatingSum normalizedJet ftaylorSeries
  exact Finset.single_le_sum
    (fun j _ => mul_nonneg
      (div_nonneg (norm_nonneg (iteratedFDeriv ℝ j f x)) (sq_nonneg (j.factorial : ℝ)))
      (pow_nonneg hz j)) hn

theorem derivativeSum_le_integral [CompleteSpace F]
    (f : E → F) (v : ℝ → E → F) (N : ℕ) (z t : ℝ) (x : E)
    (ht : 0 ≤ t) (hz : 0 ≤ z)
    (hc : ∀ n ∈ Finset.Icc 1 N,
      ContinuousOn (fun s => iteratedFDeriv ℝ n (v s) x) (Icc 0 t))
    (heq : ∀ n ∈ Finset.Icc 1 N,
      iteratedFDeriv ℝ n f x = ∫ s in 0..t, iteratedFDeriv ℝ n (v s) x) :
    derivativeSum f N z x ≤ ∫ s in 0..t, derivativeSum (v s) N z x := by
  unfold derivativeSum generatingSum normalizedJet ftaylorSeries
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_le_sum
    intro n hn
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, heq n hn]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz n)
    exact div_le_div_of_nonneg_right (intervalIntegral.norm_integral_le_integral_norm ht)
      (sq_nonneg _)
  · intro n hn
    exact (((hc n hn).norm.div_const _).mul_const _).intervalIntegrable_of_Icc ht

variable [CompleteSpace E]

omit [CompleteSpace E] in
/-- Extracting one term from the same finite sum gives a single fixed
Gevrey radius, rather than a radius enlarged at each derivative order.-/
theorem derivative_bound_of_generating_sum (f : E → F) (N n : ℕ) (R A : ℝ)
    (x : E) (hR : 0 < R) (hn : n ∈ Finset.Icc 1 N)
    (hbound : derivativeSum f N ((4*R)⁻¹) x ≤ A) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ A*(4*R)^n*(n.factorial : ℝ)^2 := by
  have hw := (derivative_term_le_sum f N n ((4*R)⁻¹) x hn (by positivity)).trans hbound
  have hm := mul_le_mul_of_nonneg_right hw (pow_nonneg (show 0 ≤ 4*R by positivity) n)
  have hid : ((4*R)⁻¹)^n*(4*R)^n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (show 4*R ≠ 0 by positivity), one_pow]
  rw [mul_assoc, hid, mul_one] at hm
  exact (div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ)^2)).mp hm

/-- The integral equation used above follows from the actual within-time
derivative identity on the closed interval, including a degenerate end.-/
theorem jet_integral_of_hasDerivWithinAt
    (ψ v : ℝ → E → E) (n : ℕ) (T : ℝ) (hψ0 : ψ 0 = 0)
    (hd : ∀ t ∈ Icc 0 T, ∀ x,
      HasDerivWithinAt (fun s => iteratedFDeriv ℝ n (ψ s) x)
        (iteratedFDeriv ℝ n (v t) x) (Icc 0 T) t)
    (hc : ∀ x, ContinuousOn (fun t => iteratedFDeriv ℝ n (v t) x) (Icc 0 T))
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : E) :
    iteratedFDeriv ℝ n (ψ t) x = ∫ s in 0..t, iteratedFDeriv ℝ n (v s) x := by
  have hcp : ContinuousOn (fun s => iteratedFDeriv ℝ n (ψ s) x) (Icc 0 t) :=
    fun s hs => (hd s ⟨hs.1,hs.2.trans ht.2⟩ x).continuousWithinAt.mono
      (Icc_subset_Icc_right ht.2)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcp
    (fun s hs => (hd s ⟨hs.1.le,(hs.2.trans_le ht.2).le⟩ x).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
    (((hc x).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
  simpa only [hψ0, iteratedFDeriv_zero, Pi.zero_apply, sub_zero] using he.symm

end EulerGevreyFlowFinite
