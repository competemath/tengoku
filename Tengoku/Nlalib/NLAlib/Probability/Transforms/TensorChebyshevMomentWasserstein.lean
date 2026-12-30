import Tengoku.Nlalib.NLAlib.Polynomial.FunctionApproximation.JacksonTensorApproximation
import Tengoku.Nlalib.NLAlib.Polynomial.FunctionApproximation.ChebyshevCube
import Tengoku.Nlalib.NLAlib.ForMathlib.MeasureTheory.CompactKantorovich

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Tensor Chebyshev moments control genuine Wasserstein distance

The finite positive Jackson polynomial is paired directly against actual laws.
The normalized tensor coefficient energy gives precisely the source's constant.
Source: MMRS, arXiv:2408.12385v3, Appendix A.1, Theorem 32.
Atlas: `chebyshev-moment-wasserstein` (tensor clause).
-/

noncomputable section
namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib 
open Real MeasureTheory Set Finset

namespace Tengoku.Nlalib.NLAlib

/-- The squared Euclidean degree of an actual tensor multi-index.-/
def tensorChebyshevIndexNormSq {d : ℕ} (α : Fin d → ℕ) : ℝ := ∑ i, (α i : ℝ) ^ 2

/-- Retained tensor indices with the constant mode removed.-/
def tensorChebyshevMomentIndices (d k : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset (fun _ : Fin d => range (k + 1))).erase 0

/-- Difference of actual normalized tensor moments of two Euclidean laws.-/
def tensorChebyshevMomentDiscrepancy {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) (α : Fin d → ℕ) : ℝ :=
  (∫ x, tensorNormalizedChebyshev α (WithLp.ofLp x) ∂μ) -
    ∫ x, tensorNormalizedChebyshev α (WithLp.ofLp x) ∂ν

/-- The source's weighted tensor moment error, with squared multi-index norm
in the denominator after squaring.-/
def tensorChebyshevMomentError {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) (k : ℕ) : ℝ :=
  sqrt (∑ α ∈ tensorChebyshevMomentIndices d k,
    (tensorChebyshevMomentDiscrepancy μ ν α / sqrt (tensorChebyshevIndexNormSq α)) ^ 2)

/--
@isnad1 id=lt.1h2v.s5.4168b54f5bc2 from=translated src=- shape=bad43111 vocab=1508c5ef
-/
theorem tensorChebyshevIndexNormSq_pos {d : ℕ} {α : Fin d → ℕ} (hα : α ≠ 0) :
    0 < tensorChebyshevIndexNormSq α := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hα
  apply sum_pos' (fun j _ => sq_nonneg (α j : ℝ))
  exact ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero (by exact_mod_cast hi)⟩

/-- The displayed finite weighted squared-error formula, with no coefficient
or density surrogate in place of the actual moments.
@isnad1 id=eq.0h4v.s7.8fe66ccf6600 from=translated src=- shape=8d9136d7 vocab=e62974b9
-/
theorem tensorChebyshevMomentError_sq {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    tensorChebyshevMomentError μ ν k ^ 2 =
      ∑ α ∈ tensorChebyshevMomentIndices d k,
        tensorChebyshevMomentDiscrepancy μ ν α ^ 2 / tensorChebyshevIndexNormSq α := by
  rw [tensorChebyshevMomentError, sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))]
  apply sum_congr rfl
  intro α _
  rw [div_pow, sq_sqrt (by unfold tensorChebyshevIndexNormSq; positivity)]

/-- Direct pairing of the actual finite tensor polynomial cancels the
constant mode because the two input laws both have mass one.
@isnad1 id=eq.2h5v.s9.a72d133c7166 from=translated src=- shape=39c19492 vocab=ac919e12
-/
theorem integral_tensorChebyshevJacksonApprox_sub_eq_sum {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ chebyshevCube (Fin d))
    (hν : ∀ᵐ x ∂ν, x ∈ chebyshevCube (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) :
    (∫ x, tensorChebyshevJacksonApprox f k x ∂μ) -
      (∫ x, tensorChebyshevJacksonApprox f k x ∂ν) =
      ∑ α ∈ tensorChebyshevMomentIndices d k, tensorChebyshevJacksonDamping k α *
        tensorChebyshevCoeff f α * tensorChebyshevMomentDiscrepancy μ ν α := by
  have hInt (m : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure m]
      (hm : ∀ᵐ x ∂m, x ∈ chebyshevCube (Fin d)) :
      (∫ x, tensorChebyshevJacksonApprox f k x ∂m) =
        ∑ α ∈ Fintype.piFinset (fun _ : Fin d => range (k + 1)),
          (tensorChebyshevJacksonDamping k α * tensorChebyshevCoeff f α) *
            ∫ x, tensorNormalizedChebyshev α (WithLp.ofLp x) ∂m := by
    unfold tensorChebyshevJacksonApprox
    rw [integral_finsetSum (f := fun α x =>
      (tensorChebyshevJacksonDamping k α * tensorChebyshevCoeff f α) *
        tensorNormalizedChebyshev α (WithLp.ofLp x)) _ (fun α _ =>
      (integrable_of_ae_mem_chebyshevCube_of_continuousOn m hm
        ((continuous_tensorNormalizedChebyshev α).comp
          (PiLp.continuous_ofLp 2 _)).continuousOn).const_mul _)]
    simp_rw [integral_const_mul]
  rw [hInt μ hμ, hInt ν hν, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  change (∑ α ∈ Fintype.piFinset (fun _ : Fin d => range (k + 1)),
    _ * tensorChebyshevMomentDiscrepancy μ ν α) = _
  have hzero : tensorChebyshevMomentDiscrepancy μ ν (0 : Fin d → ℕ) = 0 := by
    simp [tensorChebyshevMomentDiscrepancy, tensorNormalizedChebyshev]
  have hmem : (0 : Fin d → ℕ) ∈ Fintype.piFinset (fun _ : Fin d => range (k + 1)) := by
    simp
  rw [← Finset.sum_erase_add _ _ hmem, hzero, mul_zero, add_zero]
  rfl

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
