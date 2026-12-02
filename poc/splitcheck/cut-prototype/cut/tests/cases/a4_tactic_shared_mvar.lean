import CutTool
cut_record in
theorem t : ∃ n : Nat, n = 2 ∧ n + 1 = 3 := by
  refine ⟨?w, ?h1, ?h2⟩
  cut_rest 0
