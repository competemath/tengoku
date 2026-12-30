import Tengoku.Seed.Algebra.Polynomial.Eval.Degree
import Tengoku.Seed.Analysis.SpecialFunctions.Pow.Real
import Tengoku.Seed.Tactic

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-! A fixed polynomial has one uniform power bound on the whole range
x ≥ 1. This extracts an actual degree and constant for scalar cost formulas. -/

noncomputable section

namespace EulerPolynomialCost

def coefficientCost (p : Polynomial ℝ) : ℝ := 1+∑ n ∈ p.support, |p.coeff n|

/--
@isnad1 id=lt.0h1v.s3.f4049131bc25 from=translated src=- shape=b29cab32 vocab=1f71f167
-/
theorem coefficientCost_pos (p : Polynomial ℝ) : 0 < coefficientCost p := by
  unfold coefficientCost
  positivity

/--
@isnad1 id=le.1h2v.s5.090a1fd17e0e from=translated src=- shape=dffb9cdd vocab=2caa01de
-/
theorem eval_bound (p : Polynomial ℝ) (x : ℝ) (hx : 1 ≤ x) :
    |p.eval x| ≤ coefficientCost p*x^p.natDegree := by
  classical
  rw [Polynomial.eval_eq_sum,Polynomial.sum]
  calc
    _ ≤ ∑ n ∈ p.support, |p.coeff n*x^n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ p.support, |p.coeff n| * x^p.natDegree := by
      apply Finset.sum_le_sum
      intro n hn
      rw [abs_mul,abs_of_nonneg (pow_nonneg (zero_le_one.trans hx) n)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hx (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hn)))
        (abs_nonneg _)
    _ = (∑ n ∈ p.support, |p.coeff n|)*x^p.natDegree := (Finset.sum_mul ..).symm
    _ ≤ coefficientCost p*x^p.natDegree :=
      mul_le_mul_of_nonneg_right (by unfold coefficientCost; linarith)
        (pow_nonneg (zero_le_one.trans hx) _)

end EulerPolynomialCost
