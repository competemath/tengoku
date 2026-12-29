/-
Copyright (c) 2024 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn
Changed for Tengoku: copied from Mathlib (leanprover-community/mathlib4 at 3b556f815b81); import paths rewritten.
-/
module

public meta import Tengoku.Seed.Tactic.Aesop.Frontend

import Tengoku.Seed.Init

/-! # Finiteness tactic attribute -/

declare_aesop_rule_sets [finiteness]
