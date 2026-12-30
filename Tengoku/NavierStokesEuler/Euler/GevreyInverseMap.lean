import Tengoku.NavierStokesEuler.Euler.GevreyComposition
import Tengoku.NavierStokesEuler.Euler.GevreyInversePartitions

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Gevrey bounds from the actual inverse-map differential identity

If `DY = A ∘ Y` and `A` has Gevrey-two derivatives, the positive derivatives
of `Y` have the stronger bound `C * L^n * n!²` at order `n+1`, where
`L = 1 + 2*C*R`.  The proof uses the shifted Faà di Bruno weights and a
strong induction, rather than iterating the general composition radius.
-/

noncomputable section

open scoped BigOperators ContDiff

namespace EulerGevreyComposition

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/--
@isnad1 id=eq.0h6v.s7.9a3a84cb77ba from=translated src=- shape=3f8225af vocab=f72cf97c
-/
lemma predecessor_partition_bound_factorization {n : ℕ} (c : OrderedFinpartition n)
    (A B R S : ℝ) :
    (A * S^c.length * (c.length.factorial : ℝ)^2) *
        (∏ i, B * R^(c.partSize i) * ((c.partSize i - 1).factorial : ℝ)^2) =
      A * R^n * predecessorPartitionWeight (B*S) c := by
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum, sum_partSize, Finset.prod_pow]
  unfold predecessorPartitionWeight predecessorFactorialProduct
  rw [mul_pow]
  ring

def inverseMapRadius (C R : ℝ) : ℝ := 1 + 2*C*R

/--
@isnad1 id=le.2h2v.s5.043256e01996 from=translated src=- shape=6c67d60b vocab=e56d01bb
-/
lemma inverseMapRadius_ge_one (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R) :
    1 ≤ inverseMapRadius C R := by
  unfold inverseMapRadius
  nlinarith [mul_nonneg hC hR]

/--
@isnad1 id=lt.2h2v.s5.56973a92afeb from=translated src=- shape=4261138a vocab=4400f192
-/
lemma inverseMapRadius_pos (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R) :
    0 < inverseMapRadius C R := lt_of_lt_of_le zero_lt_one (inverseMapRadius_ge_one C R hC hR)

/-- Smoothness itself follows by differentiating the genuine differential
identity; it need not be supplied as an independent inverse-map assumption.
@isnad1 id=contdiff.3h4v.s8.0e242c001035 from=translated src=- shape=1b4090ac vocab=19dbe4ea
-/
theorem contDiff_of_fderiv_eq_comp
    (Y : E → F) (A : F → E →L[ℝ] F)
    (hY : Differentiable ℝ Y) (hA : ContDiff ℝ ∞ A)
    (hDY : ∀ x, fderiv ℝ Y x = A (Y x)) : ContDiff ℝ ∞ Y := by
  apply contDiff_infty.2
  intro n
  induction n with
  | zero => exact contDiff_zero.2 hY.continuous
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one]
    apply contDiff_succ_iff_fderiv.2
    refine ⟨hY, by simp, ?_⟩
    rw [show fderiv ℝ Y = A ∘ Y from funext hDY]
    exact (hA.of_le (by simp)).comp ih

/-- The differential equation follows from an actual inverse identity and
the actual inverse of the derivative of the original coordinate map.
@isnad1 id=eq.4h5v.s9.35d01e1f63a5 from=translated src=- shape=0e904a40 vocab=5e1ab990
-/
theorem fderiv_eq_inverse_field
    (X Y : E → E) (A : E → E →L[ℝ] E)
    (hX : Differentiable ℝ X) (hY : Differentiable ℝ Y)
    (hXY : ∀ x, X (Y x) = x)
    (hleft : ∀ x v, A x (fderiv ℝ X x v) = v) :
    ∀ x, fderiv ℝ Y x = A (Y x) := by
  intro x
  have hcomp := (hX (Y x)).hasFDerivAt.comp x (hY x).hasFDerivAt
  have hfun : X ∘ Y = id := funext hXY
  rw [hfun] at hcomp
  have he := hcomp.unique (hasFDerivAt_id x)
  ext v
  have hv := congrArg (fun B : E →L[ℝ] E => A (Y x) (B v)) he
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hleft] using hv

end EulerGevreyComposition
