/- Functions of my own invention, to show the evaluator is not special-cased to the two stress shapes.
Every theorem is the unchanged stock source `by decide +kernel`; `stepper.enable` routes it through the
stepper; the kernel is ON, so every piece and every final proof below is checked by Lean's kernel.
Expected output: one statistics line per theorem and "does not depend on any axioms" for each,
except `t_wf` (see there). -/
import Stepper
set_option stepper.verbose true
set_option stepper.enable true
set_option stepper.chunk 300
set_option stepper.valChunk 64
namespace More

-- 1. lists: non-tail recursion, an accumulator, large list values
def upto : Nat → List Nat
  | 0 => []
  | n+1 => n :: upto n
def rev : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => rev xs (x :: acc)
def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs
theorem t_list : sum (rev (upto 2000) []) = 1999000 := by decide +kernel
#print axioms t_list

-- 2. recursion on two arguments, tree-shaped (results are reused)
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n k + binom n (k+1)
theorem t_binom : binom 16 8 = 12870 := by decide +kernel
#print axioms t_binom

-- 3. `if`, arithmetic, fuel
def col : Nat → Nat → Nat
  | 0, _ => 0
  | f+1, n => if n ≤ 1 then 0 else if n % 2 = 0 then col f (n/2) + 1 else col f (3*n+1) + 1
theorem t_col : col 1000 27 = 111 := by decide +kernel
#print axioms t_col

-- 4. a `match` inside a body, overlapping patterns (side conditions), library functions
def cls (x : Nat) (l : List Nat) : Nat := match x, l with
  | 0, _ => 0
  | _, [] => 1
  | n+1, a :: as => a + n + as.length
def walk : Nat → List Nat → Nat → Nat
  | 0, _, acc => acc
  | f+1, l, acc =>
    match cls (f % 3) l with
    | 0 => walk f (f :: l) (acc + 1)
    | k => walk f (l.drop 1) (acc + k)
theorem t_walk : walk 600 [] 0 = 60300 := by decide +kernel
#print axioms t_walk

-- 5. Boolean connectives (lazy in the second argument), a function argument
def allEven : List Nat → Bool
  | [] => true
  | x :: xs => (x % 2 == 0) && allEven xs || false
theorem t_bool : allEven ((upto 500).map (fun x => 2 * x)) = true := by decide +kernel
#print axioms t_bool

-- 6. well-founded recursion. Stock `decide +kernel` fails on this one (the kernel does not unfold
-- well-founded definitions usefully), so the tactic is called directly. The equation lemma of a
-- well-founded definition rests on `propext` and `Quot.sound`, and so does the result.
def half (n : Nat) : Nat := if h : n < 2 then 1 else half (n / 2) + 1
theorem t_wf : half 1000000 = 20 := by step_decide
#print axioms t_wf

-- 7. statements that are not one equation
theorem t_prop : sum (upto 100) = 4950 ∧ ¬ (binom 6 3 = 21) ∧ (col 50 6 ≤ 8 ∨ 1 = 2) ∧ binom 5 2 ≠ 11 := by
  decide +kernel
#print axioms t_prop

-- 8. polymorphic functions, pairs
def len {α : Type} : List α → Nat
  | [] => 0
  | _ :: xs => len xs + 1
theorem t_poly : len ((upto 300).map (fun x => (x, [x]))) = 300 := by decide +kernel
#print axioms t_poly

-- 9. a type-class operation on a user type, structure projections
inductive U where | z | s (u : U)
def U.add : U → U → U
  | a, .z => a
  | a, .s b => .s (U.add a b)
instance : Add U := ⟨U.add⟩
def U.ofNat : Nat → U
  | 0 => .z
  | n+1 => .s (U.ofNat n)
def U.toNat : U → Nat
  | .z => 0
  | .s u => u.toNat + 1
structure Acc where (total : U) (count : Nat)
def feed : Nat → Acc → Acc
  | 0, a => a
  | n+1, a => feed n ⟨a.total + U.ofNat 3, a.count + 1⟩
theorem t_class : (feed 200 ⟨.z, 0⟩).total.toNat = 600 ∧ (feed 200 ⟨.z, 0⟩).count = 200 := by decide +kernel
#print axioms t_class

end More
