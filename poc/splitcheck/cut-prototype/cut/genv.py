#!/usr/bin/env python3
"""Variants of the big-proof shape.  genv.py <variant> <n> <out.lean>
  term      balanced tree of anonymous constructors, one leaf per line (same theorem as gen.py bigproof)
  term1     the same on ONE line (what gen.py bigproof writes)
  refine    tactic script: refine ⟨?_, ?_⟩ tree with bullets, `rfl` leaves
  repeat    tactic script: repeat' constructor, then all_goals rfl   (tiny script, big proof)
  have      flat chain: have h_i : 0 ≤ i := Nat.le_succ_of_le h_{i-1}   (term-mode `have`s in a `by` block)
  havetac   flat chain where every step is proved by a tactic: have h_i : 0 ≤ i := by exact Nat.le_succ_of_le h_{i-1}
"""
import sys
HEAD = "set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n"
def bal(leaf, lo, hi, join):
    if hi - lo == 1: return leaf(lo)
    mid = (lo + hi) // 2
    return join(bal(leaf, lo, mid, join), bal(leaf, mid, hi, join))
def stmt(n, sep=" ∧\n "):
    return bal(lambda i: f"({i} : Nat) = {i}", 0, n, lambda a, b: f"({a}{sep}{b})")
def refine(lo, hi, ind):
    if hi - lo == 1: return ind + "rfl\n"
    mid = (lo + hi) // 2
    return (ind + "refine ⟨?_, ?_⟩\n" + ind + "·\n" + refine(lo, mid, ind + "  ") + ind + "·\n" + refine(mid, hi, ind + "  "))
def main():
    v, n, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    if v == "term":
        src = HEAD + f"theorem big : {stmt(n)} :=\n  " + bal(lambda i: "rfl", 0, n, lambda a, b: f"⟨{a},\n {b}⟩") + "\n"
    elif v == "term1":
        src = HEAD + f"theorem big : {stmt(n, ' ∧ ')} :=\n  " + bal(lambda i: "rfl", 0, n, lambda a, b: f"⟨{a}, {b}⟩") + "\n"
    elif v == "refine":
        src = HEAD + f"theorem big : {stmt(n)} := by\n" + refine(0, n, "  ")
    elif v == "repeat":
        src = HEAD + f"theorem big : {stmt(n)} := by\n  repeat' constructor\n"
    elif v in ("have", "havetac"):
        rhs = (lambda i: f"Nat.le_succ_of_le h{i-1}") if v == "have" else (lambda i: f"by exact Nat.le_succ_of_le h{i-1}")
        src = HEAD + f"theorem big : (0 : Nat) ≤ {n} := by\n  have h0 : (0 : Nat) ≤ 0 := Nat.le_refl 0\n"
        src += "".join(f"  have h{i} : (0 : Nat) ≤ {i} := {rhs(i)}\n" for i in range(1, n + 1))
        src += f"  exact h{n}\n"
    else:
        sys.exit(__doc__)
    open(out, "w").write(src)
main()
