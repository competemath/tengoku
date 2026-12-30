import Tengoku.Nlalib.NLAlib.ForMathlib.Analysis.Complex.CubicalIntegralMaps
import Tengoku.Nlalib.NLAlib.ForMathlib.Analysis.Complex.RectangularGridWinding
import Tengoku.Nlalib.NLAlib.ForMathlib.Topology.CubicalSupportMaps
import Tengoku.Nlalib.NLAlib.ForMathlib.Topology.CubicalGridLinear
import Tengoku.Nlalib.NLAlib.ForMathlib.Analysis.Calculus.Path

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-! # Winding preservation through an actual close grid filling

An actual normalized filling of the difference of a piecewise smooth cycle
and a canonical grid cycle preserves their actual native winding outside
the filling domain. Regularity of the comparison chain follows from its
actual boundary-chain equality, not from smoothness of the filling squares.
-/

noncomputable section
open Set
open scoped unitInterval
namespace Complex

/-- The canonical continuous lift of the complex plane to the full-plane
domain subtype, for the native cubical contour integration interface.-/
def fullPlaneLift : C(ℂ, (univ : Set ℂ)) :=
  ⟨fun z => ⟨z, mem_univ z⟩, continuous_id.subtype_mk _⟩

end Complex
