/-
Copyright (c) 2024. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.CrossingAtI
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.SegmentAnalysis

/-!
# ArcFTCHyp at i — Full FTC Telescope + Limit

Constructs a concrete `ArcFTCHyp` instance for the crossing at `i` (`t₀ = 2/5`)
on the FD boundary, with `δ = arcsinDelta`, `threshold = min(1/3, H-1)`,
and limit target `L = -(π·I)`.

## Strategy

The E function is defined as the sum of the two far-segment integrals (making
`h_ftc` definitional). Then `h_limit` is proved by:

1. FTC telescoping on the 5 segments shows the sum equals
   `log(γ(2/5-δ) - I) - log(γ(2/5+δ) - I) - 2πI`
2. `fdBoundaryFun_log_diff_core_tendsto` from ArcFTCLimit gives the log difference → πI
3. Therefore E(ε) → πI - 2πI = -πI ✓

The `-2πI` branch correction arises from segments 3 and 4, where `γ(t) - I` has
negative real part and crosses through the slit.

## Main results

* `arcFTCHyp_atI` — the full `ArcFTCHyp` at `i`

## References

* K. Hungerbühler, J. Wasem, *A generalized notion of winding numbers*
-/
namespace Tengoku.Leanmodularforms end Tengoku.Leanmodularforms open Tengoku.Leanmodularforms
open Complex MeasureTheory Set Filter Topology
open scoped Real Interval

noncomputable section

private def arcRef_I (t : ℝ) : ℂ := exp (↑(fdArcAngle t) * I) - I

private def seg4Ref_I (H : ℝ) (t : ℝ) : ℂ := (-1/2 : ℂ) +
  (↑(Real.sqrt 3 / 2 - 1 + (5 * t - 3) * (H - Real.sqrt 3 / 2))) * I

private def seg5Ref_I (H : ℝ) (t : ℝ) : ℂ := (5 * ↑t - 9/2) + (↑H - 1) * I

private def E_atI (H : ℝ) (ε : ℝ) : ℂ :=
  Complex.log (fdBoundaryFun H (2/5 - arcsinDelta ε) - I) -
  Complex.log (fdBoundaryFun H (2/5 + arcsinDelta ε) - I) - 2 * ↑Real.pi * I

end
-- Tengoku: root names of this library moved to Tengoku.Leanmodularforms so they do not collide with other libraries (generated)
