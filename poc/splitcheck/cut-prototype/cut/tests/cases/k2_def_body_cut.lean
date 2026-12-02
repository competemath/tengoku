import CutTool
-- pass 1 only: the placeholder is an axiom, so the skeleton copy must not be compiled
cut_record in
noncomputable def k2 (n : Nat) : Nat × Nat := (n, cut% 0)
cut_piece 0 := n * 2 + 1
def k2 (n : Nat) : Nat × Nat := (n, cut% 0)
def k2' (n : Nat) : Nat × Nat := (n, n * 2 + 1)
#print k2
example : k2 3 = (3, 7) := rfl
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  logInfo m!"definition body identical to the uncut one (Expr ==): {(env.find? `k2).get!.value! == (env.find? `k2').get!.value!}"
