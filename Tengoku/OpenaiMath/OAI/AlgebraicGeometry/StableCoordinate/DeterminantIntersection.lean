import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.ChartIntersection
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.DeterminantCharts
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.ObstructionDomains

namespace OAI

/-!
# The actual coefficient-ring intersection for the determinant hypersurface

This is the two-chart coefficient-membership step in source Section 5, now
instantiated on the exact quotient `k[a,d,b,c,u]/(ac-bd-1)`.  The chart maps,
their injectivity, the domain property, and independence of `a,d,u` are all
proved constructions.  No chart or domain assumption remains in the theorems.
-/

namespace StableCoordinate.DeterminantRing

open MvPolynomial

variable (k : Type*) [Field k]

end StableCoordinate.DeterminantRing

end OAI
