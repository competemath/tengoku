/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
Changed for Tengoku: copied from Mathlib (leanprover-community/mathlib4 at 3b556f815b81); import paths rewritten.
-/
module

public import Tengoku.Seed.NumberTheory.LocalField.Basic
public import Tengoku.Seed.NumberTheory.Padics.ValuativeRel

import Tengoku.Seed.NumberTheory.Padics.ProperSpace

/-!
# `ℚ_[p]` is a non-archimedean local field

This file records the instance `IsNonarchimedeanLocalField ℚ_[p]`.
-/

public section

variable {p : ℕ} [Fact p.Prime]

/-- The `p`-adic numbers form a non-archimedean local field: the topology comes from the valuative
relation, `ℚ_[p]` is locally compact, and the valuation is nontrivial. -/
instance : IsNonarchimedeanLocalField ℚ_[p] := ⟨⟩
