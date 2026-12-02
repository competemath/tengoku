import CutTool
-- data cut inside a structurally recursive definition: the piece contains no recursive call
cut_record in
noncomputable def g3 : Nat → Nat
  | 0 => cut% 0
  | n+1 => g3 n + 1
cut_piece 0 := 40 + 2
def g3 : Nat → Nat
  | 0 => cut% 0
  | n+1 => g3 n + 1
example : g3 2 = 44 := rfl
#eval g3 5
