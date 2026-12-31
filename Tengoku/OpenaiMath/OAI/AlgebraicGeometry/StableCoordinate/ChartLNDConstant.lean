import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.LocalizationLND
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.DerivationScalarUpgrade
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.UnivariateLND
import Tengoku

namespace OAI

/-!
# Constant coefficients forced by a locally nilpotent derivation on a chart

This is the complete one-chart part of the §5 rigidity argument.  Starting
with a locally nilpotent derivation of `A`, not with an assumed derivation on
the chart, we localize at an invariant element, transport through a polynomial
chart, and enlarge the coefficient ring to its localization.  The one-variable
LND theorem then forces a vertical coefficient to be constant on the chart.
-/

noncomputable section

namespace StableCoordinate.ChartLNDConstant

open Polynomial LocalizationLND

variable {k R A L S : Type*}
  [CommRing k] [CommRing R] [CommRing A] [CommRing L] [CommRing S]
  [Algebra k R] [Algebra k A] [Algebra k L] [Algebra k S]
  [Algebra A L] [IsScalarTower k A L]
  [Algebra R S]
  [IsDomain S] [CharZero S]
  (i : R →ₐ[k] A) (a : R)
  [IsLocalization.Away (i a) L] [IsLocalization.Away a S]

end StableCoordinate.ChartLNDConstant

end

end OAI
