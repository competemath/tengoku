import CutTool
cut_record in
theorem h4 (p : Prop) (hp : p) : p ∨ False := by
  first
  | exact Or.inr (cut% 0)
  | exact Or.inl (cut% 0)
#print Cut.goal_0_0
