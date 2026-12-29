import Tengoku.Fagin.Lax678846Proofs.MachineComposition
import Tengoku.Fagin.Lax979537Proofs.PolynomialBounds

namespace Lax678846Proofs.PolynomialComposition

open Turing Lax979537Proofs.StackProgram Lax979537Proofs

/--
@isnad1 id=le.0h7v.s5.f646b818941f from=translated src=- shape=dfae454c vocab=25283eac
-/
theorem ioStore_length_le {K State : Type} {Γ : K → Type} [DecidableEq K]
    (port : K) (initial : State) (xs : List (Γ port)) (key : K) :
    ((ioStore port initial xs).stk key).length ≤ xs.length := by
  by_cases h : key = port
  · subst key; simp [ioStore]
  · simp [ioStore, h]

noncomputable def bound (p q : Polynomial Nat) : Polynomial Nat :=
  p + 6 * (Polynomial.X + p) + 4 + q.comp (Polynomial.X + p)

end Lax678846Proofs.PolynomialComposition
