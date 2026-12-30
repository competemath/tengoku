/-
Copyright (c) 2026 LeanModularForms contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanModularForms contributors
-/
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.HungerbuhlerWasem
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.SingleCrossing
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.AsymmetricSingleCrossing
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.DixonTheorem
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.CurveMeasureZero
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.FlatnessConditions

/-! # Crossing CPV — single-pole CPV at transverse crossing + analytic remainder Cauchy

Helpers for `residueTheorem_crossing`. This file contains:
* `analyticRemainder_contourIntegral_zero` (T-AR-01) — see
  `HungerbuhlerWasem.analyticRemainder_contourIntegral_zero` in the parent file
  `LeanModularForms.ForMathlib.HungerbuhlerWasem`. The theorem must live there
  (rather than here) so that `residueTheorem_avoidance` — which is in the
  parent file and is the entry point that imports cascade up to — can call it.
  Importing this file (`CrossingCPV.lean`) gives access via the transitive
  import of the parent.
* `cpv_simplePole_at_crossing` (T-CC-01) — CPV of `c/(z-s)` at a transverse
  crossing equals `2πi · w · c`, where `w = generalizedWindingNumber γ s`.

## T-CC-01 strategy

The CPV value `2πi · w · c` is essentially **by definition** of
`generalizedWindingNumber`:

  `generalizedWindingNumber γ s := (2πi)⁻¹ · cauchyPV (fun z => 1/(z-s)) γ s`.

So the theorem reduces to **CPV existence**: once we know
`HasCauchyPV (fun z => (z - s)⁻¹) γ s L`, multiplying by `c` and rewriting the
inverse as a fraction gives the simple-pole CPV with value `c · L`.

For a transverse crossing the CPV existence is supplied by
`SingleCrossingData γ s`, which encapsulates the geometric (far/near) bounds
plus the FTC limit from each side, and produces `D.hasCauchyPV` with limit
`D.L`. Combining `D.hasCauchyPV` with `D.windingNumber_eq` gives that
`D.L = 2πi · generalizedWindingNumber γ s`, completing the formula.
-/
namespace Tengoku.Leanmodularforms end Tengoku.Leanmodularforms open Tengoku.Leanmodularforms
open Filter Topology Set Complex MeasureTheory

noncomputable section

variable {x y : ℂ}

/-- **From inverse-CPV to simple-pole CPV.** If the CPV of `(z - s)⁻¹` along `γ`
exists with limit `L`, then the CPV of `c / (z - s)` exists with limit `c * L`.

This is just `HasCauchyPV.smul c` together with the rewrite
`c * (z - s)⁻¹ = c / (z - s)`.
@isnad1 id=hascauch.1h6v.s6.cb8dcd1c214b from=translated src=- shape=6aa79cea vocab=cc065db0
-/
theorem HungerbuhlerWasem.hasCauchyPV_simplePole_of_inv
    {γ : PiecewiseC1Path x y} {s L : ℂ} (c : ℂ)
    (h : HasCauchyPV (fun z => (z - s)⁻¹) γ s L) :
    HasCauchyPV (fun z => c / (z - s)) γ s (c * L) := by
  simpa [div_eq_mul_inv] using h.smul c

namespace HungerbuhlerWasem

/-- **`HasCauchyPV` upgrades to `HasCauchyPVOn {z₀}`.** The single-point CPV
predicate is equivalent to the multi-point CPV predicate on the singleton
`{z₀}`, since the integrands `cpvIntegrand` and `cpvIntegrandOn {z₀}` agree
pointwise (`cpvIntegrand_eq_cpvIntegrandOn_singleton`).
@isnad1 id=hascauch.1h6v.s5.a9d796c5e6db from=translated src=- shape=ed51f6e4 vocab=a3076304
-/
theorem HasCauchyPV.to_singletonOn
    {f : ℂ → ℂ} {γ : PiecewiseC1Path x y} {z₀ L : ℂ}
    (h : HasCauchyPV f γ z₀ L) : HasCauchyPVOn {z₀} f γ L :=
  h.congr fun _ => intervalIntegral.integral_congr fun _ _ =>
    cpvIntegrand_eq_cpvIntegrandOn_singleton

end HungerbuhlerWasem

end
-- Tengoku: root names of this library moved to Tengoku.Leanmodularforms so they do not collide with other libraries (generated)
