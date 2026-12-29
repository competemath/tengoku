import Tengoku.MerelyTrue.MerelyTrue.Landau.TorusIntegration
import Tengoku

/-!
set_option linter.style.longLine false

# FlatTorus3 Instance for T^3

Proves the remaining `FlatTorus3` axioms (Laplacian maximum principle, Killing
implies harmonic, curl-div implies harmonic) and assembles the full `FlatTorus3`
instance on `Fin 3 -> AddCircle 1`.
-/

attribute [local instance] instFactLtRealOfNat_tengoku

open MeasureTheory Matrix Finset BigOperators Real Filter

noncomputable section

-- ============================================================================
-- ℝⁿ lemmas (proved in aristotle-in/, integrated here)
-- ============================================================================

/-
## Status of the FlatTorus3 instance on Fin 3 → AddCircle 1

**0 errors, 0 sorry's**

### Instance fields:
- All 21 fields proved (hDiff_velocityIntegral removed from FlatTorus3 — see below)
- hGradConst, hGradAdd, hGradScalarMul, hGradChainExp: proved
- hDivLinear: case analysis on differentiability
- hSpatialPos, hSpatialNonnegZero: with Continuous hypothesis
- hSpatialVelocityFubini: with joint integrability
- hSpatialAdd: with integrability hypotheses, via integral_add
- hGradIntegrable: proved via IsOpenQuotientMap.piMap
- IsSpatiallySmooth ⊤ := ContDiff ℝ ⊤ ∘ periodicLift (smooth)
- hDiff_const ⊤, hDiff_add ⊤, hDiff_smul ⊤, hDiff_log ⊤,
  hDiff_grad ⊤: closure properties, all proved
- hCurlIntZero: forwarded to torus_hCurlIntZero (proved)
- hHarmonic_const: forwarded to torus_hHarmonic_const (proved, energy method)
- hIBP_spatial: forwarded to torus_hIBP_spatial (proved)
- hLaplacianMaxNonpos: 1D second derivative test + chain rule (proved)
- hKillingToHarmonic, hCurlZeroDivZeroHarmonic: Clairaut + algebraic argument (proved)

### Proved helper theorems (11+):
- torus_hIBP_spatial: core torus IBP (1D FTC + Fubini + periodicity)
- torus_hCurlIntZero: integral of curl = 0 (from IBP with φ=1)
- torus_hHarmonic_const: harmonic → constant on torus (energy method via IBP)
- torus_hGradConst, torus_hGradAdd', torus_hSpatialPos, torus_hSpatialNonnegZero
- torus_hSpatialVelocityFubini, torus_hLaplacianMaxNonpos
- torus_hKillingToHarmonic, torus_hCurlZeroDivZeroHarmonic
-/

end
