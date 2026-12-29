import Tengoku.Fagin.Lax979537Proofs.StackTransfer

namespace Lax979537Proofs.StackClear

open StackProgram StackTransfer

variable {K Aux : Type} [DecidableEq K]

def clearLoop (src : K) : BitProgram K Aux :=
  .loop (fun s => s.2.isSome) (read src)

def clear (src : K) : BitProgram K Aux := .seq (read src) (clearLoop src)

def working (base : K → List Bool) (src : K) (xs : List Bool)
    (a : Aux) (scratch : Option Bool) : BitStore K Aux :=
  ⟨(a, scratch), Function.update base src xs⟩

end Lax979537Proofs.StackClear
