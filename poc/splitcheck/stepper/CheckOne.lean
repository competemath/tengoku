/- Measuring tool (not part of the stepper): replay declarations of ONE compiled module through Lean's
kernel, one at a time, and print what each cost.

    checkone <Module> [--all | --none | --type <decl> | <decl> ...]     (LEAN_SYSROOT and LEAN_PATH must be set)

`--all`: every theorem and definition of the module; `--none`: only import (the baseline for memory).
For a theorem or definition the kernel infers the type of the value and compares it with the stated
type, which is the work `addDecl` does. Peak memory is the caller's business (`/usr/bin/time -l`). -/
import Lean
open Lean

def checkDecl (env : Environment) (n : Name) : IO (Option Float) := do
  let some ci := env.find? n | throw <| IO.userError s!"unknown declaration {n}"
  let (type, value) ← match ci with
    | .thmInfo v => pure (v.type, v.value)
    | .defnInfo v => if v.safety != .safe then return none else pure (v.type, v.value)
    | _ => return none
  let t0 ← IO.monoNanosNow
  match Kernel.check env {} value with
  | .error _ => throw <| IO.userError s!"kernel: {n}: the value does not type-check"
  | .ok ty =>
    match Kernel.isDefEq env {} ty type with
    | .ok true => pure ()
    | _ => throw <| IO.userError s!"kernel: {n}: the value does not have the stated type"
  let t1 ← IO.monoNanosNow
  return some ((t1 - t0).toFloat / 1e6)

def main (args : List String) : IO UInt32 := do
  let mod :: rest := args | throw <| IO.userError "usage: checkone <Module> [--all | --none | <decl> ...]"
  let some sysroot ← IO.getEnv "LEAN_SYSROOT" | throw <| IO.userError "set LEAN_SYSROOT"
  initSearchPath sysroot
  let env ← importModules #[{ module := mod.toName }] {} (trustLevel := 0) (loadExts := false)
  let some idx := env.getModuleIdx? mod.toName | throw <| IO.userError "module not found"
  if let ["--type", n] := rest then
    -- the statement of one declaration, as a hash and as text: to compare two modules
    let some ci := env.find? n.toName | throw <| IO.userError s!"unknown declaration {n}"
    IO.println s!"{hash ci.type} {ci.type}"
    return 0
  let names : List Name ← match rest with
    | ["--none"] => pure []
    | ["--all"] => pure <| (env.header.moduleData[idx.toNat]!.constNames.toList)
    | ns => pure (ns.map String.toName)
  let mut total := 0.0
  let mut worst := 0.0
  let mut worstName := Name.anonymous
  let mut count := 0
  for n in names do
    if let some ms ← checkDecl env n then
      total := total + ms
      count := count + 1
      if ms > worst then
        worst := ms
        worstName := n
      if names.length ≤ 8 then IO.println s!"{n}: {ms} ms"
  IO.println s!"\{\"module\": \"{mod}\", \"checked\": {count}, \"total_ms\": {total}, \"max_ms\": {worst}, \"max_decl\": \"{worstName}\"}"
  return 0
