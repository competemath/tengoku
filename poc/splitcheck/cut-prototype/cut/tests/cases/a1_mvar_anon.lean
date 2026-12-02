import CutTool
-- first component found by unifying the second: the expected type of the cut has a metavariable
cut_record in
theorem t : ∃ n : Nat, n = 2 := ⟨_, cut% 0⟩
