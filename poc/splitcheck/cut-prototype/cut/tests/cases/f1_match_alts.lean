import CutTool
cut_record in
theorem m1 (p q : Prop) (h : p ∨ q) : q ∨ p :=
  match h with
  | .inl a => cut% 0
  | .inr b => cut% 1
#print Cut.goal_0_0
cut_piece 0 := .inr a
cut_piece 1 := .inl b
theorem m1 (p q : Prop) (h : p ∨ q) : q ∨ p :=
  match h with
  | .inl a => cut% 0
  | .inr b => cut% 1
#print axioms m1
