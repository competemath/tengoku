import CutTool
cut_record in
theorem j1 (n : Nat) : n + 1 = 1 + n := by
  let m := n + 1
  show m = 1 + n
  cut_rest 0
#print Cut.goal_0_0
cut_piece 0 =>
  have hm : m = n + 1 := rfl   -- needs the VALUE of m
  omega
theorem j1 (n : Nat) : n + 1 = 1 + n := by
  let m := n + 1
  show m = 1 + n
  cut_rest 0
#print axioms j1
#print j1
