/- What the stepper does with things it does not understand, and with cheap or false statements.
Expected: r1, r3, r2 and r6 report a reason and "the original proof is kept" (the stock tactic then
proves them); r4 is done, with one small kernel-evaluated leaf; r5 is the stock error message. -/
import Stepper
set_option stepper.verbose true
set_option stepper.enable true
namespace R
inductive U where | z | s (u : U)
  deriving DecidableEq
def U.add : U → U → U
  | a, .z => a
  | a, .s b => .s (U.add a b)

-- a recursor used directly: refused whatever the size (wherever the kernel has to see through a
-- β-step, it would run an applied recursor to the end, so such terms are never left in a piece)
def viaRec (n : Nat) : Nat := Nat.rec 0 (fun _ ih => ih + 2) n
theorem r1 : viaRec 3000 = 6000 := by decide +kernel
#print axioms r1
theorem r3 : viaRec 5 = 10 := by decide +kernel

-- too few steps to bother (the threshold is the caller's)
set_option stepper.minSteps 1000 in
theorem r2 : U.add (.s .z) (.s .z) = .s (.s .z) := by decide +kernel

-- an inner comparison through a derived `DecidableEq` instance, on small values: one leaf
def same (a b : U) : Bool := if a = b then true else false
theorem r4 : same (U.add (.s .z) (.s .z)) (.s (.s .z)) = true := by decide +kernel
#print axioms r4

-- both sides evaluate to large values that got different names: comparing them is not done yet
def U.pow2 : Nat → U
  | 0 => .s .z
  | n+1 => U.add (U.pow2 n) (U.pow2 n)
theorem r6 : U.add (U.pow2 10) (U.pow2 10) = U.add (U.add (U.pow2 9) (U.pow2 10)) (U.pow2 9) := by decide +kernel
#print axioms r6

-- a false statement fails as it does without the stepper
theorem r5 : U.add (.s .z) (.s .z) = .s .z := by decide +kernel
end R
