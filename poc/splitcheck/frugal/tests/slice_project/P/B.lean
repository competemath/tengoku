import P.A
namespace P
def triple (n : Nat) : Nat := 3 * n
def Vec (n : Nat) : Type := Fin n → Nat
theorem triple_one : triple 1 = 3 := rfl
private def hidden (n : Nat) : Nat := n + 1
theorem hidden_zero : hidden 0 = 1 := rfl
end P
