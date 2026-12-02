import CutTool
theorem bar (n m : Nat) (h : n = m) (h2 : m = 7) : n = 7 := h ▸ h2
-- m is only determined by the cut-out argument
cut_record in
theorem t (k : Nat) (hk : k = 7) : k = 7 := by exact bar _ _ (cut% 0) hk
