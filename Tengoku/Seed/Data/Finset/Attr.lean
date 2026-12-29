/-
Copyright (c) 2024 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
Changed for Tengoku: copied from Mathlib (leanprover-community/mathlib4 at 3b556f815b81); import paths rewritten.
-/
module

public meta import Tengoku.Seed.Tactic.Aesop.Frontend

meta import Tengoku.Seed.Tactic.Aesop.Frontend.Basic
import Tengoku.Seed.Init

deprecated_module "use `simp [*]` instead of `finsetNonempty`" (since := "2026-11-05")
