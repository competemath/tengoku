import Tengoku.Fagin.Lax979537Proofs.StackClear
import Tengoku.Fagin.Lax979537Proofs.StackBoolean

namespace Lax979537Proofs.StackOutput

open StackProgram StackTransfer StackBoolean

variable {K Aux : Type} [DecidableEq K]

def clearPorts : List K → BitProgram K Aux
  | [] => .atom (.load (fun s => (s.1, none)))
  | key :: keys => .seq (StackClear.clear key) (clearPorts keys)

def cleared (keys : List K) (s : BitStore K Aux) : BitStore K Aux :=
  ⟨(s.state.1, none), fun key => if key ∈ keys then [] else s.stk key⟩

/-- Clear a fixed set of ports, emit the retained answer, and reset control.-/
def output (keys : List K) (port : K) (initial : ((Aux × Bool) × Bool) × Option Bool) : EvalProgram K Aux :=
  .seq (clearPorts keys)
    (.seq (.atom (.push port (fun s => s.1.2))) (.atom (.load (fun _ => initial))))

end Lax979537Proofs.StackOutput
