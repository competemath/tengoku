/- UNTRUSTED. A frugal, resumable front end for one Lean file.

   frugal <file.lean> <Module.Name> <out.olean> <state-file> <max-commands> [<max-resident-MB>]

Lean's own front end keeps something for every command it has seen, so a file's memory grows with its length,
and a file is compiled by one process from start to end. This front end:
  * runs one command at a time and keeps only the environment and the scopes;
  * after <max-commands> commands (or once it holds more than <max-resident-MB>) writes everything the next command needs to <state-file> and exits with 75;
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

/-- Resident memory of this process in MB (Linux; 0 where /proc is not there). -/
def residentMB : IO Nat := do
  try
    let s ← IO.FS.readFile "/proc/self/statm"
    match (s.splitOn " ")[1]? with
    | some pages => return pages.toNat! * 4096 / 1000000
    | none => return 0
  catch _ => return 0

partial def loop (budget maxMB n : Nat) : Frontend.FrontendM (Nat × Bool) := do
  if budget == 0 then return (n, false)
  if maxMB > 0 && n % 64 == 63 then
    if (← residentMB) > maxMB then return (n, false)
  let finished ← Frontend.processCommand
  let st ← get
  for msg in st.commandState.messages.toList do
    IO.eprint (← msg.toString)
  modify fun s => { s with
    commands := #[],
    commandState := { s.commandState with messages := {}, infoState := { enabled := false } } }
  if finished then return (n + 1, true) else loop (budget - 1) maxMB (n + 1)

unsafe def main (args : List String) : IO UInt32 := do
  let argv := args.toArray
  let file : String := argv[0]!
  let mainModule : Name := argv[1]!.toName
  let olean : System.FilePath := System.FilePath.mk argv[2]!
  let stateFile : System.FilePath := System.FilePath.mk argv[3]!
  let budget : Nat := argv[4]!.toNat!
  let maxMB : Nat := match argv[5]? with | some m => m.toNat! | none => 0
  let input ← IO.FS.readFile file
  enableInitializersExecution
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
      let (header, parserState, messages) ← Parser.parseHeader inputCtx
      let (env, messages) ← processHeader header {} messages inputCtx
      let env := env.setMainModule mainModule
      let cmdState := { Command.mkState env messages {} with infoState := { enabled := false } }
      pure ({ cmdState, parserState, done := 0, initModIdxs := getRegularInitAttrModIdxs env }, #[])
  let ((n, finished), st) ← (loop budget maxMB start.done).run { inputCtx }
    |>.run { commandState := start.cmdState, parserState := start.parserState, cmdPos := start.parserState.pos }
  if finished then
    writeModule st.commandState.env olean
    IO.eprintln s!"frugal: finished, {n} commands"
    return 0
  else
    save stateFile (links + 1) earlier { start with cmdState := st.commandState, parserState := st.parserState, done := n }
    IO.eprintln s!"frugal: paused after {n} commands"
    return 75
