import CutTool
-- the cut term's own type was the only source of the type of `this`
cut_record in
theorem g2 (n : Nat) : n = n := by
  have := cut% 0
  rfl
