import Tengoku.Nlalib.NLAlib.Estimation.Reconstruction.ChebyshevGrid
import Tengoku.Nlalib.NLAlib.Probability.Sampling.FiniteSampling
import Tengoku.Nlalib.NLAlib.Probability.Transforms.ChebyshevMomentWasserstein
import Tengoku.Seed.Analysis.InnerProductSpace.PiL2
import Tengoku.Seed.Analysis.SpecialFunctions.Pow.Real

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Probability-simplex regression of Chebyshev moments

The objective is the weighted residual norm, rather than its square. The grid
law is an actual finite probability measure. Compactness supplies a minimizer;
the approximation guarantee also allows a residual-norm optimization tolerance.

Source: Musco--Musco--Rosenblatt--Singh, Corollary 2 and Appendix C.
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
open MeasureTheory Polynomial Polynomial.Chebyshev

namespace Tengoku.Nlalib.NLAlib

/-- The positive degree Chebyshev coordinates, divided by their degrees.-/
def weightedChebyshevVector (k : ℕ) (a : ℕ → ℝ) :
    EuclideanSpace ℝ {j // j ∈ Finset.Icc 1 k} :=
  WithLp.toLp 2 (fun j => a j.1 / j.1)

/-- The weighted moment residual norm, with degree weights `1 / j²`.-/
def weightedChebyshevError (k : ℕ) (a b : ℕ → ℝ) : ℝ :=
  dist (weightedChebyshevVector k a) (weightedChebyshevVector k b)

/--
@isnad1 id=eq.0h3v.s6.ecf4b860b8fc from=translated src=- shape=9852a3c5 vocab=9ed87dca
-/
theorem weightedChebyshevError_eq_sqrt_sum (k : ℕ) (a b : ℕ → ℝ) :
    weightedChebyshevError k a b =
      Real.sqrt (∑ j ∈ Finset.Icc 1 k, ((a j - b j) / j) ^ 2) := by
  simp only [weightedChebyshevError, dist_eq_norm, weightedChebyshevVector,
    ← WithLp.toLp_sub, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, Pi.sub_apply,
    ← sub_div]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 k) (fun j => ((a j - b j) / j) ^ 2)

/--
@isnad1 id=le.0h4v.s5.4a923d6a7f1e from=translated src=- shape=7ec362ff vocab=149bab42
-/
theorem weightedChebyshevError_triangle (k : ℕ) (a b c : ℕ → ℝ) :
    weightedChebyshevError k a c ≤
      weightedChebyshevError k a b + weightedChebyshevError k b c := dist_triangle _ _ _

/--
@isnad1 id=eq.0h3v.s4.2404684f24a0 from=translated src=- shape=509dbe7c vocab=c417ad6d
-/
theorem weightedChebyshevError_comm (k : ℕ) (a b : ℕ → ℝ) :
    weightedChebyshevError k a b = weightedChebyshevError k b a := dist_comm _ _

/-- The actual Chebyshev moment sequence of a real measure.-/
def chebyshevMoments (μ : Measure ℝ) (j : ℕ) : ℝ := ∫ x, (T ℝ (j : ℤ)).eval x ∂μ

/--
@isnad1 id=eq.0h3v.s4.adec196a33c7 from=translated src=- shape=479cbb69 vocab=b779ce12
-/
theorem chebyshevMomentError_eq_weightedChebyshevError (μ ν : Measure ℝ) (k : ℕ) :
    chebyshevMomentError μ ν k = weightedChebyshevError k (chebyshevMoments μ) (chebyshevMoments ν) := by
  rw [weightedChebyshevError_eq_sqrt_sum]
  rfl

/-- The finite matrix-vector product in the moment regression objective.-/
def chebyshevGridMoments {g : ℕ} (z : Fin g → ℝ) (j : ℕ) : ℝ :=
  ∑ i, z i * (T ℝ (j : ℤ)).eval (chebyshevZero g i)

/-- The weighted residual objective is continuous on all real grid weights.
@isnad1 id=continuo.0h3v.s5.35f5ffd75be6 from=translated src=- shape=57d9b91c vocab=016147cf
-/
theorem continuous_weightedChebyshevError_gridMoments (g k : ℕ) (mhat : ℕ → ℝ) :
    Continuous (fun z : Fin g → ℝ => weightedChebyshevError k (chebyshevGridMoments z) mhat) := by
  rw [show (fun z : Fin g → ℝ => weightedChebyshevError k (chebyshevGridMoments z) mhat) =
    (fun z => Real.sqrt (∑ j ∈ Finset.Icc 1 k, ((chebyshevGridMoments z j - mhat j) / j) ^ 2))
    from funext fun z => weightedChebyshevError_eq_sqrt_sum _ _ _]
  unfold chebyshevGridMoments
  fun_prop

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
