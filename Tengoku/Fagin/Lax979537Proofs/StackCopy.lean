import Tengoku.Fagin.Lax979537Proofs.StackTransfer

namespace Lax979537Proofs.StackCopy

open StackProgram StackTransfer

variable {K Aux : Type} [DecidableEq K]

def working3 (base : K → List Bool) (src left right : K)
    (xs ys zs : List Bool) (a : Aux) (scratch : Option Bool) : BitStore K Aux :=
  ⟨(a, scratch), Function.update (Function.update (Function.update base src xs) left ys)
    right zs⟩

def forkBody (src left right : K) : BitProgram K Aux :=
  .seq (.atom (.push left (fun s => s.2.getD false)))
    (.seq (.atom (.push right (fun s => s.2.getD false))) (read src))

def forkLoop (src left right : K) : BitProgram K Aux :=
  .loop (fun s => s.2.isSome) (forkBody src left right)

/-- Consume a string, pushing its reverse onto each of two target stacks.-/
def fork (src left right : K) : BitProgram K Aux :=
  .seq (read src) (forkLoop src left right)

/-- Copy onto a target stack using an initially empty temporary stack.
The source string is restored in its original order.-/
def copy (src dst tmp : K) : BitProgram K Aux :=
  .seq (transfer src tmp) (fork tmp src dst)

end Lax979537Proofs.StackCopy
