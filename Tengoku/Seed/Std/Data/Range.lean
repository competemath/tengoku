/-
Changed for Tengoku: copied from Batteries (leanprover-community/batteries at 208461cbfb24); import paths rewritten.
-/
module -- deprecated_module: ignore

public import Tengoku.Seed.Std.Data.Range.Lemmas

deprecated_module
  "These lemmas about `Std.Legacy.Range.size` follow from `simp` or `grind`, \
  since core tags `Std.Legacy.Range.size` with `@[simp, grind =]`"
  (since := "2026-11-28")
