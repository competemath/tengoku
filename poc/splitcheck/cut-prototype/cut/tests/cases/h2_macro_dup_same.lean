import CutTool
macro "twice% " t:term : term => `(And.intro $t $t)
cut_record in
theorem h2 : (1 = 1) ∧ (1 = 1) := twice% (cut% 0)
cut_piece 0 := rfl
theorem h2 : (1 = 1) ∧ (1 = 1) := twice% (cut% 0)
#print axioms h2
