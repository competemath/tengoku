import CutTool
cut_record in
theorem g1 (n : Nat) (h : (n : Int) = 3) : (n : Int) + 0 = 3 := cut% 0
cut_piece 0 := by simpa using h
theorem g1 (n : Nat) (h : (n : Int) = 3) : (n : Int) + 0 = 3 := cut% 0
#print axioms g1
