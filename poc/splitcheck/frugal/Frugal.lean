/- UNTRUSTED. A frugal, resumable front end for one Lean file.

   frugal <file.lean> [-o out.olean] [-i out.ilean] [-c out.c] [--setup setup.json] [-D name=value]... [--module Name]

It takes `lean`'s own command line, so Lake can call it where it calls `lean` (through a wrapper that starts it
again while it exits with 75). The budget comes from the environment: FRUGAL_MAX_MB (pause once this process holds
that much; writing the state can double it, so set it to well under half of what must not be passed; default
3000), FRUGAL_MAX_COMMANDS (default: no limit), FRUGAL_STATE (where the state links go; default <out.olean>.state).

Lean's own front end keeps something for every command it has seen, so a file's memory grows with its length,
and a file is compiled by one process from start to end. This front end:
  * runs one command at a time and keeps only the environment and the scopes;
  * past its budget writes everything the next command needs to the state files and exits with 75;
  * started again with the same arguments, maps that state back in and carries on in a fresh process;
  * at the end of the file writes the ordinary compiled module and exits with 0.
The state travels with the same mechanism as Lean's own experimental `--incr-save` / `--incr-load`
(`CompactedRegion.save` relative to the imported modules, then the initializers are run again).
What it writes is an ordinary compiled module; the kernels check its declarations afterwards as always. -/
import Lean
open Lean Elab

structure Saved where
  cmdState    : Command.State
  parserState : Parser.ModuleParserState
  done        : Nat
  initModIdxs : Array Nat
  errors      : Bool := false

/-- The imported modules' files, grouped per module in the order their parts must be mapped (as Lean does it). -/
def groupRegions (paths : Array System.FilePath) : Array ModuleArtifacts := Id.run do
  let mut order : Array String := #[]
  let mut byBase : Std.HashMap String ModuleArtifacts := {}
  for p in paths do
    let (base, upd) : String × (ModuleArtifacts → ModuleArtifacts) :=
      match p.extension with
      | some "server"  => (p.withExtension "" |>.toString, fun a => { a with oleanServer? := p })
      | some "private" => (p.withExtension "" |>.toString, fun a => { a with oleanPrivate? := p })
      | some "ir"      => (p.withExtension "olean" |>.toString, fun a => { a with ir? := p })
      | some "sig"     => (p.withExtension "" |>.withExtension "olean" |>.toString, fun a => { a with irSig? := p })
      | _              => (p.toString, fun a => { a with olean? := p })
    unless byBase.contains base do
      order := order.push base
    byBase := byBase.insert base (upd (byBase.getD base {}))
  return order.map (byBase[·]!)

unsafe def mapRegions (arts : Array ModuleArtifacts) : IO (Array CompactedRegion) := do
  let mut all : Array CompactedRegion := #[]
  for a in arts do
    let mut oleanRegions : Array CompactedRegion := #[]
    for part in a.oleanParts do
      let (_, region) ← CompactedRegion.read (α := ModuleData) part oleanRegions
      oleanRegions := oleanRegions.push region
    let mut irRegions : Array CompactedRegion := #[]
    for part in a.irParts do
      let (_, region) ← CompactedRegion.read (α := ModuleData) part irRegions
      irRegions := irRegions.push region
    all := all ++ oleanRegions ++ irRegions
  return all

/- The state is a chain of files: <state>.1, <state>.2, ... Each holds only what is new since the one before
   and points into the earlier ones (and into the imported modules) instead of repeating them: Lean's saver
   cannot reliably write out again an object that itself came from a mapped file, and a chain also keeps the
   total written linear in the length of the file. <state>.deps lists the imported modules' files; <state>.n is
   the number of links. -/
def link (file : System.FilePath) (g : Nat) : System.FilePath := file.addExtension (toString g)

unsafe def save (file : System.FilePath) (g : Nat) (earlier : Array CompactedRegion) (s : Saved) : IO Unit := do
  let regions := s.cmdState.env.header.regions
  IO.FS.writeFile (file.addExtension "deps") (toJson (groupRegions (regions.map (·.filePath)))).compress
  -- the key fixes the address a link is mapped at, so every link gets its own
  let compactor ← CompactedRegion.save (link file g) (Name.mkNum `_frugal g) s (regions ++ earlier) none (allowClosures := true)
  Runtime.forget compactor
  IO.FS.writeFile (file.addExtension "n") (toString g)

unsafe def load (file : System.FilePath) (n : Nat) : IO (Saved × Array CompactedRegion) := do
  let arts : Array ModuleArtifacts ← IO.ofExcept (Json.parse (← IO.FS.readFile (file.addExtension "deps")) >>= fromJson?)
  let deps ← mapRegions arts
  let mut links : Array CompactedRegion := #[]
  let mut last : Option Saved := none
  for g in [1:n+1] do
    let (s, region) ← CompactedRegion.read (α := Saved) (link file g) (deps ++ links)
    links := links.push region
    last := some s
  let some s := last | throw <| IO.userError "frugal: no saved state"
  withImporting do
    Lean.runInitAttrsForModules s.cmdState.env s.initModIdxs {}
  enableInitializersExecution
  IO.eprintln s!"frugal: carried on from link {n}, {s.done} commands done before"
  return (s, links)

/-- Memory this process really holds, in MB: its own (anonymous) pages, not the files it has mapped. The state
links and the imported modules are mapped files; the system can drop and re-read their pages at will, and
counting them made a million-declaration file restart after every few hundred commands. Linux; 0 elsewhere. -/
def residentMB : IO Nat := do
  try
    let s ← IO.FS.readFile "/proc/self/status"
    for line in s.splitOn "\n" do
      if line.startsWith "RssAnon:" then
        match (line.splitOn " ").filter (· != "") with
        | _ :: kb :: _ => return kb.toNat! / 1000
        | _ => return 0
    return 0
  catch _ => return 0

/-- Runs commands until the file ends (true) or the budget is passed (false). Also says whether any reported an error. -/
partial def loop (budget maxMB n : Nat) (errors : Bool) : Frontend.FrontendM (Nat × Bool × Bool) := do
  if budget == 0 then return (n, false, errors)
  if maxMB > 0 && n % 64 == 63 then
    if (← residentMB) > maxMB then return (n, false, errors)
  let finished ← Frontend.processCommand
  let st ← get
  for msg in st.commandState.messages.toList do
    IO.eprint (← msg.toString)
  let errors := errors || st.commandState.messages.hasErrors
  modify fun s => { s with
    commands := #[],
    commandState := { s.commandState with messages := {}, infoState := { enabled := false } } }
  if finished then return (n + 1, true, errors) else loop (budget - 1) maxMB (n + 1) errors

/- A tactic script, run as a plain loop.

   Lean's own runner of a sequence of tactics (`evalSepTactics`) recurses once per step, and each level keeps its
   own copy of "the rest of the script" (for the editor's incremental reuse) until the whole script has ended:
   memory grows with the square of the script's length (2 GB at 8,000 one-line steps; a 100,000-step script does
   not fit in a runner). Here there is no editor and no reuse, so the same steps are run one after another with
   nothing kept. Registered in front of Lean's own elaborators for the three kinds of tactic sequence. -/
open Lean.Elab.Tactic in
def seqLoop (stx : Syntax) : TacticM Unit := do
  let steps := stx.getArgs   -- tactics at even positions, separators at odd ones
  let mut i := 0
  while i < steps.size do
    evalTactic steps[i]!
    i := i + 2

open Lean.Elab.Tactic in
unsafe def installPlainSequences : IO Unit := do
  KeyedDeclsAttribute.addBuiltin tacticElabAttribute ``Lean.Parser.Tactic.tacticSeq1Indented `Frugal.seq1Indented
    (fun stx => seqLoop stx[0])
  KeyedDeclsAttribute.addBuiltin tacticElabAttribute ``Lean.Parser.Tactic.seq1 `Frugal.seq1
    (fun stx => seqLoop stx[0])
  KeyedDeclsAttribute.addBuiltin tacticElabAttribute ``Lean.Parser.Tactic.tacticSeqBracketed `Frugal.seqBracketed
    (fun stx => do
      let initInfo ← mkInitialTacticInfo stx[0]
      withRef stx[2] <| closeUsingOrAdmit do
        withInfoContext (pure ()) initInfo
        seqLoop stx[1])

structure Args where
  file    : Option String := none
  olean   : Option System.FilePath := none
  ilean   : Option System.FilePath := none
  cFile   : Option System.FilePath := none
  setup   : Option System.FilePath := none
  module  : Option Name := none
  defs    : Array String := #[]

def parseArgs : List String → Args → Args
  | [], a => a
  | "-o" :: x :: r, a => parseArgs r { a with olean := some x }
  | "-i" :: x :: r, a => parseArgs r { a with ilean := some x }
  | "-c" :: x :: r, a => parseArgs r { a with cFile := some x }
  | "--setup" :: x :: r, a => parseArgs r { a with setup := some x }
  | "--module" :: x :: r, a => parseArgs r { a with module := some x.toName }
  | "-D" :: x :: r, a => parseArgs r { a with defs := a.defs.push x }
  | x :: r, a =>
    if x.startsWith "-D" then parseArgs r { a with defs := a.defs.push (x.drop 2).toString }
    else if x.startsWith "--setup=" then parseArgs r { a with setup := some (System.FilePath.mk (x.drop 8).toString) }
    else if x.startsWith "-" then parseArgs r a   -- --json, --root=..., and whatever else `lean` takes: not needed here
    else parseArgs r { a with file := some x }

/-- `-D name=value`, typed like the option's declaration when it is known. -/
def setOpt (opts : Options) (arg : String) : IO Options := do
  match arg.splitOn "=" with
  | [n, v] =>
    let name := n.toName
    let asBool := v == "true" || v == "false"
    match (← getOptionDecls).find? name with
    | some decl =>
      match decl.defValue with
      | .ofBool _ => return opts.set name (v == "true")
      | .ofNat _ => return opts.set name v.toNat!
      | _ => return opts.set name v
    | none =>
      if asBool then return opts.set name (v == "true")
      else match v.toNat? with
        | some k => return opts.set name k
        | none => return opts.set name v
  | _ => throw <| IO.userError s!"frugal: -D needs name=value, got {arg}"

def envNat (name : String) (dflt : Nat) : IO Nat := do
  match (← IO.getEnv name) with
  | some v => return v.toNat?.getD dflt
  | none => return dflt

unsafe def main (argv : List String) : IO UInt32 := do
  let args := parseArgs argv {}
  let some file := args.file | do IO.eprintln "frugal: no source file"; return 2
  let setup? ← args.setup.mapM ModuleSetup.load
  let mainModule : Name := (setup?.map (·.name)).getD (args.module.getD `Main)
  let stateFile : System.FilePath ← do
    match (← IO.getEnv "FRUGAL_STATE") with
    | some s => pure (System.FilePath.mk s)
    | none => pure ((args.olean.getD (System.FilePath.mk (file ++ ".olean"))).addExtension "state")
  let maxMB ← envNat "FRUGAL_MAX_MB" 3000
  let budget ← envNat "FRUGAL_MAX_COMMANDS" (10 ^ 15)
  let input ← IO.FS.readFile file
  enableInitializersExecution
  if (← IO.getEnv "FRUGAL_PLAIN_SEQ") != some "0" then
    installPlainSequences
  initSearchPath (← findSysroot)
  let inputCtx := Parser.mkInputContext input file
  let countFile := stateFile.addExtension "n"
  let mut links : Nat := 0
  if (← countFile.pathExists) then
    links := (← IO.FS.readFile countFile).trimAscii.toString.toNat!
  let (start, earlier) : Saved × Array CompactedRegion ←
    if links > 0 then
      load stateFile links
    else do
      let mut opts : Options := {}
      for d in args.defs do
        opts ← setOpt opts d
      let (header, parserState, messages) ← Parser.parseHeader inputCtx
      let hdr : HeaderSyntax := header
      let (env, messages) ← match setup? with
        | some setup => do
          setup.dynlibs.forM Lean.loadDynlib
          opts := opts.mergeBy (fun _ _ hOpt => hOpt) setup.options.toOptions
          Elab.processHeaderCore (leakEnv := true) (HeaderSyntax.startPos hdr) (setup.imports?.getD (HeaderSyntax.imports hdr))
            (strictOr setup.isModule (HeaderSyntax.isModule hdr)) opts messages inputCtx 0 setup.plugins setup.name setup.package? setup.importArts
        | none => do
          let (env, messages) ← processHeader header opts messages inputCtx
          pure (env.setMainModule mainModule, messages)
      for msg in messages.toList do
        IO.eprint (← msg.toString)
      if messages.hasErrors then return 1
      let cmdState := { Command.mkState env {} opts with infoState := { enabled := false } }
      pure ({ cmdState, parserState, done := 0, initModIdxs := getRegularInitAttrModIdxs env }, #[])
  let ((n, finished, errors), st) ← (loop budget maxMB start.done start.errors).run { inputCtx }
    |>.run { commandState := start.cmdState, parserState := start.parserState, cmdPos := start.parserState.pos }
  if !finished then
    save stateFile (links + 1) earlier { start with cmdState := st.commandState, parserState := st.parserState, done := n, errors }
    IO.eprintln s!"frugal: paused after {n} commands"
    return 75
  IO.eprintln s!"frugal: finished, {n} commands, {links + 1} process(es)"
  if errors then return 1
  let env := st.commandState.env
  if let some olean := args.olean then
    writeModule env olean
  if let some ilean := args.ilean then
    -- the editor index: not made (nothing in the pipeline reads it), but Lake expects the file
    IO.FS.writeFile ilean "{\"version\":4,\"module\":\"\",\"directImports\":[],\"references\":{},\"decls\":{}}"
  if let some c := args.cFile then
    let data ← Compiler.LCNF.emitC mainModule |>.toIO' { fileName := file, fileMap := default } { env }
    IO.FS.writeFile c data
  -- the links are only needed while the file is being compiled
  for g in [1:links+1] do
    try IO.FS.removeFile (link stateFile g) catch _ => pure ()
  for ext in ["n", "deps"] do
    try IO.FS.removeFile (stateFile.addExtension ext) catch _ => pure ()
  return 0
