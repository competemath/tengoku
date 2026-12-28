/-
Changed for Tengoku: copied from Batteries (leanprover-community/batteries at 208461cbfb24); import paths rewritten.
-/
module -- shake: keep-all

public meta import Lean.Elab.Tactic.ElabTerm
public meta import Tengoku.Seed.Std.Linter
public meta import Tengoku.Seed.Std.Tactic.Init
public meta import Tengoku.Seed.Std.Tactic.SeqFocus
public meta import Tengoku.Seed.Std.Util.ProofWanted

-- This is an import only file for common tactics used throughout Batteries
