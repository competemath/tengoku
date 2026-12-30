import Tengoku.Nlalib.NLAlib.Probability.Transforms.ChebyshevKernelMeasure
import Tengoku.Nlalib.NLAlib.Probability.Transforms.TensorChebyshevMomentWasserstein
import Tengoku.Nlalib.NLAlib.ForMathlib.MeasureTheory.CompactWassersteinTriangle

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Tensor smoothing of an ambient cube law

Lift a law supported on the closed cube to the cube subtype, apply the actual
positive Jackson kernel, and compose its displacement with a moment bound.
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
open MeasureTheory
namespace Tengoku.Nlalib.NLAlib
variable {d : ℕ}

/-- The squared normalized tensor discrepancies are symmetric in the two laws.
@isnad1 id=eq.0h4v.s6.dae9a4ab0d7c from=translated src=- shape=65d020ae vocab=b6c942ed
-/
theorem tensorChebyshevMomentError_comm (μ ν : Measure (EuclideanSpace ℝ (Fin d))) (M : ℕ) :
    tensorChebyshevMomentError μ ν M = tensorChebyshevMomentError ν μ M := by
  unfold tensorChebyshevMomentError
  congr 1
  apply Finset.sum_congr rfl
  intro α _
  unfold tensorChebyshevMomentDiscrepancy
  ring

/-- The native subtype law of a measure supported on the Chebyshev cube.-/
def chebyshevCubeLift (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (chebyshevCube (Fin d)) := μ.comap Subtype.val

/-- A supported probability law remains a probability law under the lift.
@isnad1 id=isprobab.1h2v.s8.cb75c1360975 from=translated src=- shape=29a0a0d7 vocab=33a7cd66
-/
theorem isProbabilityMeasure_chebyshevCubeLift
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ chebyshevCube (Fin d)) :
    IsProbabilityMeasure (chebyshevCubeLift μ) :=
  (MeasurableEmbedding.subtypeVal isCompact_chebyshevCube.measurableSet).isProbabilityMeasure_comap
    (by simpa using hμ)

/-- Mapping the lift back to the ambient Euclidean space exactly returns the law.
@isnad1 id=eq.1h2v.s8.dc5430031eca from=translated src=- shape=7a9dbde0 vocab=2346f110
-/
theorem map_chebyshevCubeLift
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hμ : ∀ᵐ x ∂μ, x ∈ chebyshevCube (Fin d)) :
    (chebyshevCubeLift μ).map Subtype.val = μ := by
  rw [chebyshevCubeLift, map_comap_subtypeVal isCompact_chebyshevCube.measurableSet,
    Measure.restrict_eq_self_of_ae_mem hμ]

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
