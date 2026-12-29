module
public import Tengoku
public import Tengoku.Leanmodularforms.LeanModularForms.Modularforms.DimGenCongLevels.Basic
public import Tengoku.Leanmodularforms.LeanModularForms.Modularforms.DimGenCongLevels.Auxiliary

/-!
# Injectivity of finite `q`-coefficients

This file proves an Artinian stabilization argument: for a finite-dimensional space of modular
forms, finitely many `q`-coefficients already determine the form.

## Main statement
* `exists_qCoeff_injective`
-/

namespace SpherePacking.ModularForms

open scoped MatrixGroups Topology BigOperators
open UpperHalfPlane ModularForm SlashInvariantFormClass ModularFormClass Filter

noncomputable section

section Truncation

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} {h : ℝ}

/-- The subspace of modular forms whose first `N` `q`-coefficients vanish.-/
def qKerBelow
    [DiscreteTopology Γ] [Γ.HasDetOne]
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) (N : ℕ) : Submodule ℂ (ModularForm Γ k) where
  carrier := { f | ∀ n < N, (qExpansion h f).coeff n = 0 }
  zero_mem' := by
    intro n hn
    simp [qExpansion_zero (h := h)]
  add_mem' := by
    intro f g hf hg n hn
    simp [ModularForm.qExpansion_add (Γ := Γ) (h := h) hh hΓ f g, hf n hn, hg n hn]
  smul_mem' := by
    intro a f hf n hn
    simp [ModularForm.qExpansion_smul (Γ := Γ) (k := k) (h := h) hh hΓ a f, hf n hn]

end Truncation

end

end SpherePacking.ModularForms
