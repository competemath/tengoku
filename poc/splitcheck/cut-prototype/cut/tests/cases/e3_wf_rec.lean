import CutTool
cut_record in
theorem r3 (n : Nat) : n / 2 ≤ n := by
  if h : n < 2 then cut_rest 0
  else
    have := r3 (n - 2)
    omega
termination_by n
decreasing_by omega
#print Cut.goal_0_0
cut_piece 0 => omega
theorem r3 (n : Nat) : n / 2 ≤ n := by
  if h : n < 2 then cut_rest 0
  else
    have := r3 (n - 2)
    omega
termination_by n
decreasing_by omega
#print axioms r3
