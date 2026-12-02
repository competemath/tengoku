/- lean --run SameType.lean <a.olean> <b.olean> <Decl.name> : is the TYPE of the declaration the same Expr in both files? -/
import Lean
open Lean
def main (args : List String) : IO UInt32 := do
  let (a, _) ← readModuleData args[0]!
  let (b, _) ← readModuleData args[1]!
  let n := args[2]!.toName
  let some ca := a.constants.find? (·.name == n) | throw <| IO.userError "not in first file"
  let some cb := b.constants.find? (·.name == n) | throw <| IO.userError "not in second file"
  IO.println s!"{n}: types identical (Expr ==): {ca.type == cb.type}; level params equal: {ca.levelParams == cb.levelParams}"
  return 0
