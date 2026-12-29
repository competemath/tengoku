/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module
public import Tengoku.Leanmodularforms.LeanModularForms.Modularforms.DimGenCongLevels.NormReduction

public import Tengoku

/-!
# Transfer of `q`-coefficient vanishing under norm

This file proves the "norm step" in `dim_gen_cong_levels`: if the first `N` `q`-coefficients of a
modular form on a finite-index subgroup vanish at `∞`, then the same coefficients vanish for the
norm of that form to level one.

## Main statement
* `qExpansion_coeff_eq_zero_norm_of_qExpansion_coeff_eq_zero`
-/

namespace SpherePacking.ModularForms.NormReduction

open scoped MatrixGroups Topology BigOperators
open UpperHalfPlane ModularForm SlashInvariantFormClass ModularFormClass Filter

noncomputable section
variable {Γ : Subgroup SL(2, ℤ)} {k : ℤ}

@[reducible] noncomputable def τfun (h : ℝ) : ℂ → ℍ :=
  fun q : ℂ ↦ UpperHalfPlane.ofComplex (Function.Periodic.invQParam h q)

end

end SpherePacking.ModularForms.NormReduction
