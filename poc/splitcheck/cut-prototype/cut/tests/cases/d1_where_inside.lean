import CutTool
cut_record in
theorem w1 (n : Nat) : n + 0 = n := helper n
where helper (k : Nat) : k + 0 = k := cut% 0
cut_piece 0 := rfl
theorem w1 (n : Nat) : n + 0 = n := helper n
where helper (k : Nat) : k + 0 = k := cut% 0
#print axioms w1
