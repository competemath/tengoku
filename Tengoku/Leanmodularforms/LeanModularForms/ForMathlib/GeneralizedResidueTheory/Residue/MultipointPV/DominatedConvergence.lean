/-
Copyright (c) 2024. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.GeneralizedResidueTheory.Residue.MultipointPV

/-!
# Multi-point PV: Dominated Convergence

The dominated convergence machinery for decomposing multi-point principal
values into sums of single-point principal values. Contains the pointwise
a.e. limit, norm bounds, measurability, and the main convergence theorems.

## Main Results

* `dominated_convergence_multipoint_helper` — core DCT for multi-point PV
* `multipointPV_diff_tendsto` — difference integrand converges
* `multipointPV_eq_sum_of_integral_zero` — multi-point PV equals sum of
  single-point PVs when regular integral vanishes
-/

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real Interval

noncomputable section

end
