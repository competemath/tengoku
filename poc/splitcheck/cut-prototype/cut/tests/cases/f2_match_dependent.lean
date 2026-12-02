import CutTool
cut_record in
theorem m2 (n : Nat) (h : n ≠ 0) : ∃ k, n = k + 1 :=
  match n, h with
  | 0, h => absurd rfl h
  | k+1, _ => cut% 0
#print Cut.goal_0_0
cut_piece 0 := ⟨k, rfl⟩
theorem m2 (n : Nat) (h : n ≠ 0) : ∃ k, n = k + 1 :=
  match n, h with
  | 0, h => absurd rfl h
  | k+1, _ => cut% 0
#print axioms m2
