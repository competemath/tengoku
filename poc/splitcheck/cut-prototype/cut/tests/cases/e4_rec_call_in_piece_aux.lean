import CutTool
set_option cut.auxDecls true
set_option linter.unusedVariables false
cut_record in
theorem r2 : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n+1 => cut% 0
#print Cut.goal_0_0
cut_piece 0 := congrArg Nat.succ (r2 n)
theorem r2 : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n+1 => cut% 0
#print axioms r2
