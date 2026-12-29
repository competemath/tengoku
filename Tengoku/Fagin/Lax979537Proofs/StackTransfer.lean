import Tengoku.Fagin.Lax979537Proofs.StackProgram
import Tengoku

namespace Lax979537Proofs.StackTransfer

open StackProgram

variable {K Aux : Type}

abbrev BitStore (K Aux : Type) := Store (fun _ : K => Bool) (Aux × Option Bool)
abbrev BitProgram (K Aux : Type) := Program (fun _ : K => Bool) (Aux × Option Bool)

def read (src : K) : BitProgram K Aux :=
  .atom (.pop src (fun s b => (s.1, b)))

def transferBody (src dst : K) : BitProgram K Aux :=
  .seq (.atom (.push dst (fun s => s.2.getD false))) (read src)

def transferLoop (src dst : K) : BitProgram K Aux :=
  .loop (fun s => s.2.isSome) (transferBody src dst)

/-- Move a bit string from one stack onto another, in reversed order.
The auxiliary finite state and every other stack are preserved.-/
def transfer (src dst : K) : BitProgram K Aux :=
  .seq (read src) (transferLoop src dst)

def working [DecidableEq K] (base : K → List Bool) (src dst : K)
    (xs ys : List Bool) (a : Aux) (scratch : Option Bool) : BitStore K Aux :=
  ⟨(a, scratch), Function.update (Function.update base src xs) dst ys⟩

end Lax979537Proofs.StackTransfer
