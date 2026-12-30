import Tengoku.Nlalib.NLAlib.ForMathlib.Analysis.Complex.CubicalGridWindingComparison
import Tengoku.Nlalib.NLAlib.ForMathlib.Analysis.Complex.CubicalWindingVariation
import Tengoku.Nlalib.NLAlib.ForMathlib.Topology.BoundedComplementFill
import Tengoku.Nlalib.NLAlib.ForMathlib.Topology.RectangularGridCycleApproximation
import Tengoku.Nlalib.NLAlib.ForMathlib.Topology.RectangularGridCellBounds

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-! # Support of the actual finite grid filling

Outside the bounded-complement fill of the original trace, actual winding
vanishes. The close comparison preserves that winding at every sufficiently
distant cell center. Exact cell-coefficient isolation therefore forces all
cells needed by the finite filling to remain inside the specified open
neighborhood of the filled trace.
-/

noncomputable section
open Set Metric Bornology
open scoped unitInterval
namespace Complex
open Cubical Cubical.RectangularGrid

/-- A cycle contained in `C` has zero actual winding outside the fill of
`C`, even when `C` contains additional points beyond its actual trace.
@isnad1 id=eq.3h3v.s10.0efbc87cbeb7 from=translated src=- shape=827c654d vocab=55dedd12
-/
theorem cubicalWindingIntegral_eq_zero_of_not_mem_boundedComplementFill
    {C : Set ℂ} (Γ : OneChain C) (hc : boundaryOne Γ = 0)
    (hΓ : ∀ γ ∈ Γ.support, ContDiffOn ℝ 1 (cubicalPath γ).extend I)
    {τ : ℂ} (hτ : τ ∉ boundedComplementFill C) : cubicalWindingIntegral Γ τ = 0 := by
  obtain ⟨hoff, hunbounded⟩ := not_mem_boundedComplementFill_iff.mp hτ
  apply cubicalWindingIntegral_eq_zero_of_unbounded_preconnected Γ hc hΓ
    isPreconnected_connectedComponentIn (S := connectedComponentIn Cᶜ τ)
    (fun z hz => fun ht => connectedComponentIn_subset Cᶜ τ hz (cubicalTrace_subset Γ ht))
    hunbounded (mem_connectedComponentIn hoff)

end Complex
