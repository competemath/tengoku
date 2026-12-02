import CutTool
macro "twice% " t:term : term => `(And.intro $t $t)
cut_record in
theorem h1 : (1 = 1) ∧ (2 = 2) := twice% (cut% 0)
