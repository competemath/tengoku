/- Definitions for the streaming test (`step_emit`). The parts are compiled against this module, so
the functions cannot live in the file that states the theorems. -/
namespace ED
inductive U where | z | s (u : U)
  deriving DecidableEq
def U.add : U → U → U
  | a, .z => a
  | a, .s b => .s (U.add a b)
def U.pow2 : Nat → U
  | 0 => .s .z
  | n+1 => U.add (U.pow2 n) (U.pow2 n)
def U.even : U → Bool
  | .z => true
  | .s .z => false
  | .s (.s u) => U.even u
def U.toNat : U → Nat
  | .z => 0
  | .s u => u.toNat + 1

structure Acc where
  total : Nat
  odd   : Nat
def step (a : Acc) (x : Nat) : Acc :=
  if x % 2 = 1 then { a with total := a.total + x, odd := a.odd + 1 } else { a with total := a.total + x }
def run : List Nat → Acc → Acc
  | [], a => a
  | x :: xs, a => run xs (step a x)
def upto : Nat → List Nat
  | 0 => []
  | n+1 => n :: upto n

def viaRec (n : Nat) : Nat := Nat.rec 0 (fun _ ih => ih + 2) n
end ED
