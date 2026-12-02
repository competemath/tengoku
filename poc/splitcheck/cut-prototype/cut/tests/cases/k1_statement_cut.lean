import CutTool
-- round A: the statement pieces are recorded, the proof cut is not (its goal mentions a placeholder)
cut_record in
theorem k1 (a b : Nat) (h : a = b) : (cut% 0) ∧ (cut% 1) := ⟨cut% 2, h⟩
#print Cut.goal_0_0
cut_piece 0 := (a + 0 = b ∧ b = a)
cut_piece 1 := a = b
#print Cut.aux_0_0
-- round C: statement pieces are spliced, the proof cut is recorded against the real statement
cut_record in
theorem k1 (a b : Nat) (h : a = b) : (cut% 0) ∧ (cut% 1) := ⟨cut% 2, h⟩
#print Cut.goal_2_0
cut_piece 2 := ⟨h, h.symm⟩
theorem k1 (a b : Nat) (h : a = b) : (cut% 0) ∧ (cut% 1) := ⟨cut% 2, h⟩
theorem k1' (a b : Nat) (h : a = b) : (a + 0 = b ∧ b = a) ∧ (a = b) := ⟨⟨h, h.symm⟩, h⟩
#print axioms k1
#print k1
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let t1 := (env.find? `k1).get!.type
  let t2 := (env.find? `k1').get!.type
  logInfo m!"statement identical to the uncut one (Expr ==): {t1 == t2}"
