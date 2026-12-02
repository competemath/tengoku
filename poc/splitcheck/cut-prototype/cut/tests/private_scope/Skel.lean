import CutTool
namespace N
private theorem secret (a : Nat) : a + 0 = a := rfl
theorem pub (a : Nat) : Nat.succ a = a + 1 := rfl
local notation "ZZ" => (0 : Nat)
open Nat in
cut_record in
theorem usesPriv (a : Nat) : (a + ZZ = a ∧ succ a = a + 1) ∧ a + ZZ = a := ⟨⟨cut% 0, cut% 1⟩, cut% 2⟩
