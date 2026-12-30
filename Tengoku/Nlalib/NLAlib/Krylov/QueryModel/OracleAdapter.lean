import Tengoku.Nlalib.NLAlib.Krylov.QueryModel.Program

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-! # Response adapters preserve the number of primitive oracle queries -/
namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
namespace Tengoku.Nlalib.NLAlib.QueryProgram
variable {Q R S β : Type*} {q : ℕ}

/-- Interpret each primitive response through a fixed function, with no extra
oracle call. In particular, known matrix scales can be removed this way.-/
def adaptResponses (g : S → R) : {q : ℕ} → QueryProgram Q R β q → QueryProgram Q S β q
  | _, .pure value => .pure value
  | _, .query value next => .query value (fun response => adaptResponses g (next (g response)))

/-- Running an adapted strategy is exactly running its original strategy with
the correspondingly adapted oracle.
@isnad1 id=eq.0h8v.s5.09e75deff1da from=translated src=- shape=016b7237 vocab=1edf0743
-/
@[simp] theorem run_adaptResponses (g : S → R) (f : Q → S) (p : QueryProgram Q R β q) :
    (adaptResponses g p).run f = p.run (g ∘ f) := by
  induction p with
  | pure value => rfl
  | query value next ih => exact ih (g (f value))

end Tengoku.Nlalib.NLAlib.QueryProgram
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
