/-
Copyright (c) 2024. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.GeneralizedResidueTheory.Residue.MultipointPV
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.GeneralizedResidueTheory.Residue.MultipointPV.DominatedConvergence
import Tengoku

/-!
# Generalized Residue Theorem -- Base Infrastructure

Multi-point PV existence, helper lemmas, and the core generalized residue theorem
for piecewise C1 immersions passing through poles. This file provides the
infrastructure used by both the convex and null-homologous versions.

## Main Results

* `cauchyPrincipalValueOn_singular_sum` -- multi-point PV exists when
  each singular term has PV
* `generalizedResidueTheorem'` -- CPV equals `2 pi i . Sigma winding . residue`
  (convex domain, with explicit PV hypothesis)
* `residueAt` -- residue via contour integral
* `generalizedResidueTheorem_higher_order_tendsto` -- higher-order Tendsto formulation
  (no convexity needed)
* Helper lemmas: `hasSimplePoleAt_sum_div_sub`, `differentiableOn_sum_div_sub`,
  `residueSimplePole_sum_div_sub`, `continuousAt_sum_remainder`

The convex-domain theorems `generalizedResidueTheorem`,
`generalizedResidueTheorem_higher_order`, and
`generalizedResidueTheorem_higher_order_simple` are in `GeneralizedTheorem.lean`,
where they are proved as corollaries of the null-homologous versions.
-/
namespace Tengoku.Leanmodularforms end Tengoku.Leanmodularforms open Tengoku.Leanmodularforms
open Complex MeasureTheory Set Filter Topology Metric
open scoped Real Interval

noncomputable section

/-- If PV of f exists, then PV of c * f exists (scaling by constant).
@isnad1 id=cauchypr.1h6v.s5.78b4ac3c3871 from=translated src=- shape=54e7a53f vocab=43aacae0
-/
lemma Tengoku.Leanmodularforms.CauchyPrincipalValueExists'.const_mul
    {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ} {z₀ : ℂ} (c : ℂ)
    (h : CauchyPrincipalValueExists' f γ a b z₀) :
    CauchyPrincipalValueExists' (fun z => c * f z) γ a b z₀ :=
  let ⟨_, hL⟩ := h; ⟨_, hL.const_mul c⟩

end
-- Tengoku: root names of this library moved to Tengoku.Leanmodularforms so they do not collide with other libraries (generated)
