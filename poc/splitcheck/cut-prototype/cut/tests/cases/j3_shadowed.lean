import CutTool
cut_record in
theorem j3 (h : 1 = 1) (h : 2 = 2) (x : Nat) (x : Fin 3) : x.val < 3 ∧ 2 = 2 := by
  cut_rest 0
#print Cut.goal_0_0
cut_piece 0 => exact ⟨x.isLt, h⟩
theorem j3 (h : 1 = 1) (h : 2 = 2) (x : Nat) (x : Fin 3) : x.val < 3 ∧ 2 = 2 := by
  cut_rest 0
#print axioms j3
