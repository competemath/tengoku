import P.B
namespace P
theorem t1 : double 2 = 4 := rfl
theorem t2 : triple 2 = 6 := by simp [triple]
def v : Vec 2 := fun _ => 0
theorem t3 (n : Nat) : double n + triple n = 5 * n := by unfold double triple; omega
end P
