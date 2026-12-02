import CutTool
theorem foo (n : Nat) (h : n = n) : n + 0 = n := rfl
-- `_` is found from the expected type; the cut is postponed until then
cut_record in
theorem t : 5 + 0 = 5 := foo _ (cut% 0)
cut_piece 0 := rfl
theorem t : 5 + 0 = 5 := foo _ (cut% 0)
#print axioms t
