#!/usr/bin/env python3
"""A branching tactic script with bullets, inaccessible names, a `let`, a `cases`, nested bullets.
gen_branch.py <lines per branch> <out.lean>"""
import sys
k, out = int(sys.argv[1]), sys.argv[2]
def filler(ind, name, prop, start, n):
    s = f"{ind}have {name}0 : {prop} := {start}\n"
    return s + "".join(f"{ind}have {name}{i} : {prop} := {name}{i-1}\n" for i in range(1, n))
src = f"""namespace Br
theorem base (p : Prop) (h : p) : p := h
theorem br (p q r : Prop) (n : Nat) (hn : n = 3) : p → q ∧ r → (p ∧ q) ∧ (r ∧ n + 0 = 3) ∧ (∃ m, m = n + 1) := by
  intro _ hqr
  cases hqr
  let m := n + 1
  have hm : m = 4 := by simp [m, hn]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rename_i hp _ _
{filler("      ", "a", "p", "base p hp", k)}      exact a{k-1}
    · rename_i hq _
{filler("      ", "b", "q", "hq", k)}      exact b{k-1}
  · constructor
{filler("    ", "c", "r", "by assumption", k)}    exact c{k-1}
    subst hn
{filler("    ", "d", "3 + 0 = 3", "rfl", k)}    exact d{k-1}
  · refine ⟨m, ?_⟩
{filler("    ", "e", "m = n + 1", "rfl", k)}    exact e{k-1}
end Br
"""
open(out, "w").write(src)
