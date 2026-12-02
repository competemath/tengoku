import CutTool
cut_record in
theorem w3 (n : Nat) : 0 + n = n :=
  let rec go : ∀ k : Nat, 0 + k = k
    | 0 => rfl
    | k+1 => cut% 0
  go n
#print Cut.goal_0_0
cut_piece 0 := congrArg Nat.succ (go k)
