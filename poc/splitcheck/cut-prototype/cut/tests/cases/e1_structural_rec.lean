import CutTool
cut_record in
theorem r1 : ∀ n : Nat, 0 + n = n
  | 0 => cut% 0
  | n+1 => congrArg Nat.succ (r1 n)
#print Cut.goal_0_0
cut_piece 0 := rfl
theorem r1 : ∀ n : Nat, 0 + n = n
  | 0 => cut% 0
  | n+1 => congrArg Nat.succ (r1 n)
#print axioms r1
