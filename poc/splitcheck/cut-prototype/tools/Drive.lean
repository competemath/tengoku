/-
Minimal frontend driver:  lean --run Drive.lean <file.lean> [--noinfo] [--parse-only] [--per-command]
Runs the classic command loop (parse one command, elaborate it) with the info trees optionally off,
and reports per-phase times. With --parse-only it only parses and reports the size of the Syntax tree.
-/
import Lean
open Lean Elab

partial def synStats (stx : Syntax) : Nat × Nat × Nat :=  -- nodes, atoms+idents, missing
  match stx with
  | .node _ _ args => args.foldl (init := (1, 0, 0)) fun (a, b, c) x => let (a', b', c') := synStats x; (a + a', b + b', c + c')
  | .atom .. => (0, 1, 0)
  | .ident .. => (0, 1, 0)
  | .missing => (0, 0, 1)

unsafe def main (args : List String) : IO UInt32 := do
  let file := (args.filter (!·.startsWith "--"))[0]!
  let noInfo := args.contains "--noinfo"
  let ranges := args.contains "--ranges"
  let parseOnly := args.contains "--parse-only" || ranges
  let input ← IO.FS.readFile file
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let inputCtx := Parser.mkInputContext input file
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx
  let mut cmdState := Command.mkState env messages {}
  cmdState := { cmdState with infoState.enabled := !noInfo }
  let mut ps := parserState
  let mut msgs := messages
  let mut i := 0
  if ranges then IO.println s!"\{\"header_end\": {parserState.pos.byteIdx}}"
  repeat
    let t0 ← IO.monoMsNow
    let scope := cmdState.scopes.head!
    let pmctx := { env := cmdState.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
    let (cmd, ps', msgs') := Parser.parseCommand inputCtx pmctx ps msgs
    let t1 ← IO.monoMsNow
    ps := ps'; msgs := msgs'
    let (n, a, m) := synStats cmd
    let bytes := (cmd.getTailPos?.getD 0).byteIdx - (cmd.getPos?.getD 0).byteIdx
    if ranges then
      -- peel `set_option .. in` / `open .. in` wrappers to find the kind of the inner command
      let rec inner (c : Syntax) (fuel : Nat) : Name := match fuel with
        | 0 => c.getKind
        | fuel + 1 => if c.getKind == ``Parser.Command.in then inner c[2] fuel else c.getKind
      let k := inner cmd 20
      let k := if k == ``Parser.Command.declaration then cmd.find? (fun s => s.getKind matches .str `Lean.Parser.Command "theorem" | .str `Lean.Parser.Command "definition" | .str `Lean.Parser.Command "instance" | .str `Lean.Parser.Command "example" | .str `Lean.Parser.Command "abbrev" | .str `Lean.Parser.Command "opaque" | .str `Lean.Parser.Command "inductive" | .str `Lean.Parser.Command "structure") |>.map (·.getKind) |>.getD k else k
      IO.println s!"\{\"start\": {(cmd.getPos?.getD 0).byteIdx}, \"stop\": {ps'.pos.byteIdx}, \"kind\": \"{k}\"}"
    else if bytes > 2000 then
      if args.contains "--syntax-size" then
        -- exact size of the Syntax object graph: write it as a compacted region (the .olean format) and stat the file
        let tmp : System.FilePath := s!"{file}.syntax.bin"
        let _ ← CompactedRegion.save tmp `syn cmd #[] none
        let sz := (← tmp.metadata).byteSize
        IO.FS.removeFile tmp
        IO.println s!"cmd {i}: Syntax tree = {sz} bytes compacted = {sz.toFloat / bytes.toFloat} x source bytes"
      IO.println s!"cmd {i}: {bytes} source bytes, parse {t1 - t0} ms, syntax nodes {n}, atoms/idents {a}, missing {m}"
    if Parser.isTerminalCommand cmd then break
    unless parseOnly do
      let cmdCtx : Command.Context := { cmdPos := ps.pos, fileName := file, fileMap := inputCtx.fileMap, snap? := none, cancelTk? := none }
      let (_, st) ← (Command.elabCommandTopLevel cmd |>.run cmdCtx |>.run cmdState).toIO (fun _ => IO.userError "elab exception")
      cmdState := st
      let t2 ← IO.monoMsNow
      if bytes > 2000 then IO.println s!"cmd {i}: elab {t2 - t1} ms"
    i := i + 1
  for m in cmdState.messages.toList do IO.print (← m.toString)
  for m in msgs.toList do IO.print (← m.toString)
  return 0
