/- lean --run RollDump.lean <dir> <Module>
Every constant a module adds, together with the parts it was written as (modules `<Module>._frugal.p*`): one line
each, sorted: name, kind, universe parameters, and structural hashes of the type and the value. Two dumps of the
same file, one compiled plainly and one as a chain of parts, must be identical. Also: the module's attribute and
extension entries are compared through their count per extension. -/
import Lean
open Lean

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

def valueOf : ConstantInfo → Option Expr
  | .defnInfo v => some v.value | .thmInfo v => some v.value | .opaqueInfo v => some v.value | _ => none

def ours (m : Name) (n : Name) : Bool := n == m || m.isPrefixOf n && (n.components.drop m.components.length).head? == some `_frugal

unsafe def main (args : List String) : IO Unit := do
  let [dir, mod] := args | throw <| IO.userError "usage: RollDump <dir> <Module>"
  let m := mod.toName
  initSearchPath (← findSysroot) [dir]
  enableInitializersExecution
  let env ← importModules #[{ module := m }] {} (loadExts := true)
  let mut lines : Array String := #[]
  let mut entries : Std.HashMap String Nat := {}
  for i in [0:env.header.moduleNames.size] do
    let mn := env.header.moduleNames[i]!
    unless ours m mn do continue
    let md := env.header.moduleData[i]!
    for c in md.constants do
      let v := (valueOf c).map (·.hash) |>.getD 0
      lines := lines.push s!"{c.name} {kind c} {c.levelParams} {c.type.hash} {v}"
    for (ext, es) in md.entries do
      entries := entries.insert ext.toString (entries.getD ext.toString 0 + es.size)
  for (k, v) in entries.toArray.qsort (·.1 < ·.1) do
    lines := lines.push s!"entries {k} {v}"
  for l in lines.qsort (· < ·) do
    IO.println l
