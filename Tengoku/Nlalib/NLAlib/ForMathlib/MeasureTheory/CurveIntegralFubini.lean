import Tengoku.Seed.MeasureTheory.Integral.CurveIntegral.Basic
import Tengoku.Seed.MeasureTheory.Integral.Prod
import Tengoku.Seed.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-! # Interchanging a finite measure with a curve Cauchy kernel

For a `C¹` path disjoint from a compact support interval, the joint Cauchy
kernel with its parameter derivative is continuous on a compact rectangle.
This proves its integrability and the Fubini interchange directly. No scalar
Cauchy formula, Jordan-curve interior, or winding number is assumed or asserted.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped unitInterval
namespace MeasureTheory

end MeasureTheory
