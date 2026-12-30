import Tengoku.NavierStokesEuler.Euler.GevreyGeneratingAlgebra
import Tengoku.NavierStokesEuler.Euler.GevreyFlowBootstrap

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-! The finite Gevrey-two generating sum obeys an actual composition
estimate.  In contrast to replacing all jets by one order-dependent bound,
this estimate retains the finite sum of the inner derivatives. -/

noncomputable section

open scoped BigOperators ContDiff Polynomial

namespace EulerGevreyGeneratingComposition

open EulerGevreyComposition EulerGevreyGeneratingAlgebra

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def normalizedJet (P : FormalMultilinearSeries ℝ E F) (n : ℕ) : ℝ :=
  ‖P n‖/(n.factorial : ℝ)^2

def generatingSum (P : FormalMultilinearSeries ℝ E F) (N : ℕ) (z : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, normalizedJet P n*z^n

/--
@isnad1 id=le.1h5v.s6.b27a810afa3e from=translated src=- shape=a3e19d85 vocab=f887956b
-/
theorem generatingSum_nonneg (P : FormalMultilinearSeries ℝ E F)
    (N : ℕ) (z : ℝ) (hz : 0 ≤ z) : 0 ≤ generatingSum P N z :=
  Finset.sum_nonneg fun n _ => mul_nonneg (by unfold normalizedJet; positivity) (pow_nonneg hz n)

end EulerGevreyGeneratingComposition
