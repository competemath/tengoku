/-
Changed for Tengoku: copied from Batteries (leanprover-community/batteries at 208461cbfb24); import paths rewritten.
-/
module -- shake: keep-all

public import Tengoku.Seed.Std.Lean.HashMap

deprecated_module
  "This module has been moved to `leanprover-community/batteries-recycling`; \
  the `Std.HashMap` functions `findEntry?` and `ofListWith` are now in `Batteries.Lean.HashMap`"
  (since := "2026-11-28")
