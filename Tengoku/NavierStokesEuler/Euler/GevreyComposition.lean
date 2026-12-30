import Tengoku.NavierStokesEuler.Euler.GevreyCompositionPartitions
import Tengoku.Seed.Analysis.Calculus.ContDiff.Comp

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Composition preserves the Gevrey-two factorial bound

The inner function is only bounded in positive derivative orders, allowing
unbounded coordinate changes such as a flow on all of Euclidean space.
The Faà di Bruno partition estimate gives the fixed output radius
`R * (B*S + 2)`, independently of the derivative order.
-/

noncomputable section

open scoped BigOperators ContDiff

namespace EulerGevreyComposition

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/--
@isnad1 id=eq.0h6v.s7.0ffa76806755 from=translated src=- shape=d5ca7136 vocab=b917f5a4
-/
lemma partition_bound_factorization {n : ℕ} (c : OrderedFinpartition n)
    (A B R S : ℝ) :
    (A * S^c.length * (c.length.factorial : ℝ)^2) *
        (∏ i, B * R^(c.partSize i) * ((c.partSize i).factorial : ℝ)^2) =
      A * R^n * partitionWeight (B*S) c := by
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum, sum_partSize, Finset.prod_pow]
  unfold partitionWeight factorialProduct
  rw [mul_pow]
  ring

end EulerGevreyComposition
