import Tengoku.Nlalib.NLAlib.ForMathlib.Topology.RectangularGridApproximation
import Tengoku.Nlalib.NLAlib.ForMathlib.Topology.RectangularGridQuantization

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-! # Actual finite grid approximation of a continuous cycle

The local edge fillings assemble linearly. Their endpoint connectors cancel
against the native endpoint boundary of the cycle, leaving an actual
normalized filling of the difference from a finite grid cycle.
-/

noncomputable section
open Set Metric
open scoped unitInterval
namespace Cubical.RectangularGrid
variable {m n : ℕ} {C : Set ℂ}

/-- Extend the actual endpoint-to-grid connectors linearly to endpoint chains.-/
def connectorChainMap (x : Fin (m + 1) → ℝ) (y : Fin (n + 1) → ℝ)
    (q : C → Fin (m + 1) × Fin (n + 1)) : (C →₀ ℤ) →ₗ[ℤ] OneChain ℂ :=
  Finsupp.linearCombination ℤ (fun z => Finsupp.single (quantizerConnector x y q z) 1)

/-- The connector map of an edge boundary is exactly its final connector
minus its initial connector.
@isnad1 id=eq.0h8v.s10.5df8a84c9c73 from=translated src=- shape=1027d0a4 vocab=0f4b2b38
-/
theorem connectorChainMap_boundaryOne_single
    (x : Fin (m + 1) → ℝ) (y : Fin (n + 1) → ℝ)
    (q : C → Fin (m + 1) × Fin (n + 1)) (γ : C(I, C)) (k : ℤ) :
    connectorChainMap x y q (boundaryOne (Finsupp.single γ k)) =
      k • Finsupp.single (quantizerConnector x y q (γ 1)) 1 -
        k • Finsupp.single (quantizerConnector x y q (γ 0)) 1 := by
  simp [boundaryOne, connectorChainMap, smul_sub]

end Cubical.RectangularGrid
