import CutTool
set_option cut.auxDecls true
cut_record in
theorem w2 (n : Nat) : n + 0 = n ∧ True := ⟨cut% 0, trivial⟩
where helper (k : Nat) : k + 0 = k := rfl
#print Cut.goal_0_0
cut_piece 0 := helper n
theorem w2 (n : Nat) : n + 0 = n ∧ True := ⟨cut% 0, trivial⟩
where helper (k : Nat) : k + 0 = k := rfl
#print axioms w2
#print w2
