import CutTool
section
variable {α : Type} [inst : Inhabited α] (xs : List α) (unused : Nat)
cut_record in
theorem v1 (h : xs = []) : xs.length = 0 := cut% 0
#print Cut.goal_0_0
cut_piece 0 := by simp [h]
theorem v1 (h : xs = []) : xs.length = 0 := cut% 0
set_option autoImplicit true
cut_record in
theorem ab (h : n = m) : m = (n : Nat) := cut% 1
#print Cut.goal_1_0
cut_piece 1 := h.symm
theorem ab (h : n = m) : m = (n : Nat) := cut% 1
end
#print axioms v1
#print axioms ab
#check @v1
#check @ab
