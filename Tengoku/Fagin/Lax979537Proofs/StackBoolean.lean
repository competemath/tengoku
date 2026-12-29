import Tengoku.Fagin.Lax979537Proofs.StackTransfer

namespace Lax979537Proofs.StackBoolean

open StackProgram StackTransfer

variable {K Aux : Type} [DecidableEq K]

abbrev EvalStore (K Aux : Type) := BitStore K ((Aux × Bool) × Bool)
abbrev EvalProgram (K Aux : Type) := BitProgram K ((Aux × Bool) × Bool)

/-- Evaluators return one Boolean, reset the spare/scratch registers, and
restore every input and private stack. The outer auxiliary state is framed.-/
def result (b : Bool) (s : EvalStore K Aux) : EvalStore K Aux :=
  ⟨(((s.state.1.1.1, true), b), none), s.stk⟩

def Returns (p : EvalProgram K Aux) (s : EvalStore K Aux) (b : Bool) (cost : Nat) : Prop :=
  Executes p s (result b s) cost

def answer (b : Bool) : EvalProgram K Aux :=
  .atom (.load (fun s => (((s.1.1.1, true), b), none)))

def negate : EvalProgram K Aux :=
  .atom (.load (fun s => (((s.1.1.1, true), !s.1.2), none)))

def save (port : K) : EvalProgram K Aux :=
  .atom (.push port (fun s => s.1.2))

def combine (port : K) (op : Bool → Bool → Bool) : EvalProgram K Aux :=
  .atom (.pop port (fun s b => (((s.1.1.1, true), op (b.getD false) s.1.2), none)))

def binary (port : K) (op : Bool → Bool → Bool) (p q : EvalProgram K Aux) : EvalProgram K Aux :=
  .seq p (.seq (save port) (.seq q (combine port op)))

def saved (port : K) (b : Bool) (s : EvalStore K Aux) : EvalStore K Aux :=
  ⟨(result b s).state, Function.update s.stk port (b :: s.stk port)⟩

end Lax979537Proofs.StackBoolean
