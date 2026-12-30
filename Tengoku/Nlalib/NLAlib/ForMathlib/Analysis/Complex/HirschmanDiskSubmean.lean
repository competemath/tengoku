import Tengoku.Seed.Analysis.Complex.JensenFormula
import Tengoku.Seed.Tactic.FieldSimp

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# A regularized logarithmic submean inequality

An explicit two-coordinate Cauchy--Schwarz witness reduces the regularized
logarithm to ordinary scalar Jensen. Its upper bound is at least one, so the
total real logarithm at boundary zeros never masquerades as an extended log.
-/

noncomputable section

open Real Set Metric MeromorphicOn
open scoped ComplexConjugate

namespace Complex

/-- The holomorphic scalar Cauchy--Schwarz witness used for regularization.-/
def regularizedLogWitness (a : ℂ) (ε : ℝ) (z : ℂ) : ℂ :=
  (conj a * z + ((ε ^ 2 : ℝ) : ℂ)) / ((ε * sqrt (normSq a + ε ^ 2) : ℝ) : ℂ)

/--
@isnad1 id=eq.1h2v.s6.945506e2ff8f from=translated src=- shape=5780dc22 vocab=5af72b80
-/
theorem regularizedLogWitness_self (a : ℂ) {ε : ℝ} (hε : 0 < ε) :
    regularizedLogWitness a ε a = ((sqrt (normSq a + ε ^ 2) / ε : ℝ) : ℂ) := by
  have hP : 0 < normSq a + ε ^ 2 := add_pos_of_nonneg_of_pos (normSq_nonneg _) (sq_pos_of_pos hε)
  have hS : sqrt (normSq a + ε ^ 2) ≠ 0 := ne_of_gt (sqrt_pos.2 hP)
  unfold regularizedLogWitness
  rw [← normSq_eq_conj_mul_self, ← ofReal_add, ← ofReal_div]
  apply congrArg ofReal
  apply (div_eq_iff (mul_ne_zero (ne_of_gt hε) hS)).2
  rw [show sqrt (normSq a + ε ^ 2) / ε * (ε * sqrt (normSq a + ε ^ 2)) =
    sqrt (normSq a + ε ^ 2) ^ 2 by field_simp]
  exact (sq_sqrt hP.le).symm

/--
@isnad1 id=le.0h3v.s7.cad107832d66 from=translated src=- shape=3b2298e6 vocab=7b4900b8
-/
theorem normSq_regularizedLogWitness_numerator_le (a z : ℂ) (ε : ℝ) :
    normSq (conj a * z + ((ε ^ 2 : ℝ) : ℂ)) ≤
      (normSq a + ε ^ 2) * (normSq z + ε ^ 2) := by
  have hid : (normSq a + ε ^ 2) * (normSq z + ε ^ 2) -
      normSq (conj a * z + ((ε ^ 2 : ℝ) : ℂ)) = ε ^ 2 * normSq (a - z) := by
    simp only [normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im,
      ofReal_re, ofReal_im, sub_re, sub_im]
    ring
  have hpos := mul_nonneg (sq_nonneg ε) (normSq_nonneg (a - z))
  linarith

/-- The witness's norm is bounded by the regularized norm of its input.
@isnad1 id=le.1h3v.s6.cec2791b93cb from=translated src=- shape=ced5d272 vocab=daf69ccf
-/
theorem norm_regularizedLogWitness_le (a z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ‖regularizedLogWitness a ε z‖ ≤ sqrt (normSq z + ε ^ 2) / ε := by
  have hPa : 0 < normSq a + ε ^ 2 := add_pos_of_nonneg_of_pos (normSq_nonneg _) (sq_pos_of_pos hε)
  have hPz : 0 < normSq z + ε ^ 2 := add_pos_of_nonneg_of_pos (normSq_nonneg _) (sq_pos_of_pos hε)
  have hSa : 0 < sqrt (normSq a + ε ^ 2) := sqrt_pos.2 hPa
  have hSz : 0 < sqrt (normSq z + ε ^ 2) := sqrt_pos.2 hPz
  rw [regularizedLogWitness, norm_div, norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos hε hSa)]
  apply (div_le_iff₀ (mul_pos hε hSa)).2
  rw [show sqrt (normSq z + ε ^ 2) / ε * (ε * sqrt (normSq a + ε ^ 2)) =
    sqrt (normSq z + ε ^ 2) * sqrt (normSq a + ε ^ 2) by field_simp]
  have h := normSq_regularizedLogWitness_numerator_le a z ε
  rw [normSq_eq_norm_sq] at h
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hSz.le hSa.le)).mp
  rw [mul_pow, sq_sqrt hPz.le, sq_sqrt hPa.le]
  simpa only [mul_comm] using h

end Complex
