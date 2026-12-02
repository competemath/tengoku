import CutTool
cut_record in
theorem j2 : ∀ (p q : Prop), p ∧ q → q := by
  intro _ _ h
  cases h
  cut_rest 0
#print Cut.goal_0_0
cut_piece 0 =>
  rename_i a b hp hq
  exact hq
theorem j2 : ∀ (p q : Prop), p ∧ q → q := by
  intro _ _ h
  cases h
  cut_rest 0
#print axioms j2
