/- UNTRUSTED. A frugal, resumable front end for one Lean file.

   frugal <file.lean> [-o out.olean] [-i out.ilean] [-c out.c] [--setup setup.json] [-D name=value]... [--module Name]

It takes `lean`'s own command line, so Lake can call it where it calls `lean` (through a wrapper that starts it
again while it exits with 75). The budget comes from the environment: FRUGAL_MAX_MB (pause once this process holds
that much; writing the state can double it, so set it to well under half of what must not be passed; default
3000), FRUGAL_MAX_COMMANDS (default: no limit), FRUGAL_STATE (where the state links go; default <out.olean>.state).

Long tactic scripts are cut into segments (see "A tactic script, run as a plain loop and cut into segments"):
FRUGAL_CUT_STEPS (steps of a declaration's outermost tactic block before a cut; default 2000; 0 = never cut, and
then this program does exactly what it did before cuts existed), FRUGAL_CUT_MIN_REST (do not cut with fewer steps
left; default a quarter of FRUGAL_CUT_STEPS), FRUGAL_MAX_PIECES (pause after this many segments in one process;
default: no limit), FRUGAL_CUT_KERNEL=0 (do not have the kernel check each segment as it is made),
FRUGAL_CUT_DEFS=1 (also cut proofs that sit inside definitions and instances; by default only theorems are
cut, so that every definition is exactly what stock Lean makes), FRUGAL_CUT_LOG=1 (say on stderr where each cut
was made and what each segment cost).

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

/-- The rest of a tactic script that was cut off a declaration: to be elaborated on its own, later, possibly by
another process. Plain data only (it travels in the state links). -/
structure Piece where
  /-- the placeholder `axiom <decl>._cut_<k> : ∀ kept hypotheses, goal` that closed the goal at the cut -/
  axName     : Name
  /-- the declaration the script belongs to (further cuts of this piece are named after it) -/
  declName   : Name
  /-- how many hypotheses the statement binds (`∀` and `let` alike) -/
  arity      : Nat
  /-- the WHOLE top-level script (tactics at even positions); one shared object, never copied per piece -/
  steps      : Array Syntax
  /-- index in `steps` of this piece's first step -/
  start      : Nat
  /-- identifier (and every dotted prefix of it) ↦ index of the last step that mentions it; made once per script -/
  lastUse    : Std.HashMap Name Nat
  -- the elaboration context at the cut
  opts       : Options
  ns         : Name
  openDecls  : List OpenDecl
  levelNames : List Name

/-- A command whose declaration was cut and whose pieces are not all elaborated yet. -/
structure Pending where
  /-- the state before the command, to compile it again without cuts if a piece fails -/
  preCmd    : Command.State
  preParser : Parser.ModuleParserState
  queue     : Array Piece
  /-- `values.size` before this command -/
  valuesAt  : Nat
  /-- the cut names of this command, in the order they were made -/
  cuts      : Array Name
  /-- the command's own messages, printed once its pieces are in (dropped if it is compiled again) -/
  held      : Array String

structure Saved where
  cmdState    : Command.State
  parserState : Parser.ModuleParserState
  done        : Nat
  initModIdxs : Array Nat
  errors      : Bool := false
  /-- the proofs of the pieces elaborated so far: `<decl>._cut_<k>` ↦ closed value -/
  values      : Array (Name × Expr) := #[]
  pending     : Option Pending := none
  nextCut     : Nat := 0
  /-- the last command of the file has been run (only its pieces may be left) -/
  finished    : Bool := false
  /-- declarations compiled again without cuts so far (for the closing line only) -/
  redone      : Nat := 0
  /-- a hash of the source text this state was made from: a state is never carried on with another text -/
  source      : UInt64 := 0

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

/- ## A tactic script, run as a plain loop and cut into segments

   Lean's own runner of a sequence of tactics (`evalSepTactics`) recurses once per step, and each level keeps its
   own copy of "the rest of the script" (for the editor's incremental reuse) until the whole script has ended:
   memory grows with the square of the script's length (2 GB at 8,000 one-line steps; a 100,000-step script does
   not fit in a runner). Here there is no editor and no reuse, so the same steps are run one after another with
   nothing kept. Registered in front of Lean's own elaborators for the three kinds of tactic sequence.

   That leaves time quadratic (a name is looked up by scanning the whole local context) and about 27 KB a step.
   So the OUTERMOST tactic sequence of a `by` block is also cut: after FRUGAL_CUT_STEPS steps, if exactly one goal
   is open, it is a proposition, and neither it nor the hypotheses kept contain unknowns, then
     * the hypotheses the rest of the script can name (and what they and the goal depend on, and instances) are
       kept, the others dropped;
     * `axiom <decl>._cut_<k> : ∀ kept, goal` is added to the working environment and closes the goal;
     * the rest of the script is queued as a `Piece`. The driver elaborates it after the command, against that
       statement, with the same loop (so it is cut again), and keeps the proof as data;
     * when the module is written every `._cut_<k>` is a THEOREM with that proof (`writeModuleWith`).
   A piece that fails (a dropped hypothesis was needed by `assumption`, `simp [*]`, `omega`, ...) cannot prove
   anything else, its statement is fixed; the driver then compiles the whole command again without cuts. -/

/-- steps before a cut; 0 = never cut -/
initialize cutSteps  : IO.Ref Nat ← IO.mkRef 0
/-- a cut needs at least this many steps left -/
initialize cutMinRest : IO.Ref Nat ← IO.mkRef 1
/-- off while a command is compiled again after a failed piece -/
initialize cutOn     : IO.Ref Bool ← IO.mkRef true
/-- nesting of tactic sequences being run; only the outermost one (0) is cut -/
initialize cutDepth  : IO.Ref Nat ← IO.mkRef 0
/-- the pieces cut off while the current command (or piece) was elaborated -/
initialize cutQueue  : IO.Ref (Array Piece) ← IO.mkRef #[]
/-- number of the next cut in this module -/
initialize cutNext   : IO.Ref Nat ← IO.mkRef 0
initialize cutLog    : IO.Ref Bool ← IO.mkRef false
/-- the declaration being elaborated is a `theorem` (set by `noteDeclaration`; true while a piece runs) -/
initialize cutInTheorem : IO.Ref Bool ← IO.mkRef false
/-- FRUGAL_CUT_DEFS=1: also cut proofs inside definitions and instances -/
initialize cutDefs   : IO.Ref Bool ← IO.mkRef false

/-- Every identifier in `stx`, and every dotted prefix of it, is last mentioned at step `j`. -/
partial def noteIdents (j : Nat) (stx : Syntax) (m : Std.HashMap Name Nat) : Std.HashMap Name Nat :=
  match stx with
  | .ident _ _ val _ => prefixes val.eraseMacroScopes m
  | .node _ _ args => args.foldl (fun m a => noteIdents j a m) m
  | _ => m
where
  prefixes (n : Name) (m : Std.HashMap Name Nat) : Std.HashMap Name Nat :=
    match n with
    | .str p _ => prefixes p (m.insert n j)
    | .num p _ => prefixes p m
    | .anonymous => m

def indexIdents (steps : Array Syntax) : Std.HashMap Name Nat := Id.run do
  let mut m : Std.HashMap Name Nat := {}
  let mut j := 0
  while j < steps.size do
    m := noteIdents j steps[j]! m
    j := j + 2
  return m

def isCutName : Name → Bool
  | .str _ s => s.startsWith "_cut_"
  | _ => false

open Lean.Elab.Tactic Lean.Meta in
/-- Tries to cut the script before step `i`. True if the goal was closed by a placeholder and the rest queued. -/
def tryCut (declName : Name) (steps : Array Syntax) (i : Nat) (lastUse : Std.HashMap Name Nat) : TacticM Bool := do
  let opts ← getOptions
  if Elab.async.get opts then return false          -- the queue and the depth are not per thread
  if (← getEnv).header.isModule then return false   -- visibility of the placeholder in a `module`: not worked out
  -- A proof inside a definition is abstracted by Lean into `<def>._proof_<n>`; cut, that constant and the
  -- definition's value would differ from stock (in a proof only, but they would differ). So: theorems only.
  unless (← cutInTheorem.get) || (← cutDefs.get) do return false
  let [g] ← getUnsolvedGoals | return false
  g.withContext do
    let T ← instantiateMVars (← g.getType)
    if T.hasMVar then return false
    unless (← isProp T) do return false              -- data is never cut: a definition must keep its value
    -- which hypotheses to keep: walk the context from the newest one back
    let decls := (← getLCtx).foldl (init := #[]) fun acc d => if d.isImplementationDetail then acc else acc.push d
    let mut used : CollectFVars.State := collectFVars {} T
    for inst in (← getLocalInstances) do
      used := used.add inst.fvar.fvarId!
    let mut seen : NameSet := {}
    let mut kept : Array Expr := #[]
    for d in decls.reverse do
      let nm := d.userName
      let mut k := used.fvarSet.contains d.fvarId || d.binderInfo.isInstImplicit
      if !k then
        if nm.hasMacroScopes then
          k := true                                    -- unnameable: `rename_i`, `next`, `case` reach these by position
        else if !seen.contains nm then                 -- only the newest hypothesis of a name can be named
          k := nm == `this || (lastUse.get? nm).any (· ≥ i)
      seen := seen.insert nm
      if k then
        let ty ← instantiateMVars d.type
        if ty.hasMVar then return false
        used := collectFVars used ty
        -- a `have` keeps its value in the context but nothing may look at it: only a real `let` is followed
        if let some v := d.value? then
          let v ← instantiateMVars v
          if v.hasMVar then return false
          used := collectFVars used v
        kept := kept.push d.toExpr
    let fvars := kept.reverse
    let stmt ← instantiateMVars (← mkForallFVars fvars T (usedLetOnly := false))
    if stmt.hasMVar || stmt.hasFVar then return false -- e.g. the goal depends on the recursion handle
    let us := (collectLevelParams {} stmt).params.toList
    let k ← cutNext.modifyGet fun k => (k, k + 1)
    let axName := Name.str declName s!"_cut_{k}"
    if (← getEnv).contains axName then return false
    addDecl <| .axiomDecl { name := axName, levelParams := us, type := stmt, isUnsafe := false }
    -- the placeholder applied to the kept hypotheses (a `let` in the statement takes no argument)
    let mut t := stmt
    let mut args := #[]
    for x in fvars do
      match t with
      | .forallE _ _ b _ => args := args.push x; t := b
      | .letE _ _ _ b _ => t := b
      | _ => throwError "frugal: internal error, the statement of {axName} has too few binders"
    g.assign (mkAppN (mkConst axName (us.map mkLevelParam)) args)
    cutQueue.modify (·.push {
      axName, declName, arity := fvars.size, steps, start := i, lastUse, opts,
      ns := (← getCurrNamespace), openDecls := (← getOpenDecls), levelNames := (← Term.getLevelNames) })
    if (← cutLog.get) then
      IO.eprintln s!"frugal: cut {axName} before step {i / 2 + 1} of {(steps.size + 1) / 2}; kept {fvars.size} of {decls.size} hypotheses"
    return true

open Lean.Elab.Tactic in
/-- Runs `steps[start:]` (tactics at even positions, separators at odd ones), cutting when the budget is used. -/
def runScript (declName? : Option Name) (steps : Array Syntax) (start : Nat) (lastUse? : Option (Std.HashMap Name Nat)) :
    TacticM Unit := do
  let on ← cutOn.get
  let allSteps ← cutSteps.get
  let budget := if on && declName?.isSome then allSteps else 0
  let minRest ← cutMinRest.get
  let mut lastUse? := lastUse?
  let mut nextTry := start + 2 * budget
  let mut i := start
  while i < steps.size do
    if budget > 0 && i ≥ nextTry then
      if (steps.size - i + 1) / 2 ≥ minRest then
        let lastUse ← match lastUse? with
          | some m => pure m
          | none => let m := indexIdents steps; lastUse? := some m; pure m
        if (← tryCut declName?.get! steps i lastUse) then
          return
      -- not here (several goals, unknowns, data): try again a little later
      nextTry := i + 2 * max 1 (budget / 10)
    evalTactic steps[i]!
    i := i + 2

open Lean.Elab.Tactic in
def seqLoop (stx : Syntax) : TacticM Unit := do
  let depth ← cutDepth.get
  cutDepth.set (depth + 1)
  try
    if depth == 0 && (← cutSteps.get) > 0 then
      runScript (← Term.getDeclName?) stx.getArgs 0 none
    else
      let steps := stx.getArgs   -- tactics at even positions, separators at odd ones
      let mut i := 0
      while i < steps.size do
        evalTactic steps[i]!
        i := i + 2
  finally
    cutDepth.set depth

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

/-- Runs in front of Lean's elaborator of declarations, only to note whether this one is a `theorem`. -/
unsafe def installDeclarationNote : IO Unit :=
  KeyedDeclsAttribute.addBuiltin Command.commandElabAttribute ``Lean.Parser.Command.declaration `Frugal.noteDeclaration
    (fun stx => do
      cutInTheorem.set (stx[1].getKind == ``Lean.Parser.Command.theorem)
      throwUnsupportedSyntax)

/- ## The pieces -/

open Lean.Elab.Tactic Lean.Meta in
/-- The proof of a piece: a goal of the placeholder's statement, the hypotheses introduced under their own names,
the rest of the script run on it. -/
def pieceTerm (p : Piece) : TermElabM Expr := do
  let ci ← getConstInfo p.axName
  let mvar ← mkFreshExprSyntheticOpaqueMVar ci.type
  let (_, g) ← mvar.mvarId!.introNP p.arity
  let rest ← Tactic.run g do
    runScript (some p.declName) p.steps p.start (some p.lastUse)
    Term.synthesizeSyntheticMVars (postpone := .no)
  unless rest.isEmpty do
    throwError "unsolved goals\n{goalsToMessageData rest}"
  let v ← instantiateMVars mvar
  if v.hasMVar then throwError "the proof still contains unknowns"
  if v.hasFVar then throwError "the proof is not closed"
  if v.hasSorry then throwError "the proof contains sorry"
  return v

def namePrefixes : Name → List Name
  | .anonymous => []
  | n@(.str q _) => n :: namePrefixes q
  | n@(.num q _) => n :: namePrefixes q

/-- `pieceTerm` in the scope the cut was made in: options, namespace, open declarations (with their scoped
instances and notations switched on again), universe names. -/
def pieceCmd (p : Piece) : Command.CommandElabM (Except String Expr) := do
  let savedDepth := (← get).maxRecDepth
  modify fun s => { s with maxRecDepth := maxRecDepth.get p.opts }
  let run : Command.CommandElabM (Except String Expr) := do
    try
      let v ← Command.liftTermElabM <| Term.withDeclName p.axName <| pieceTerm p
      return .ok v
    catch e =>
      return .error (← e.toMessageData.toString)
  let inScope : Command.CommandElabM (Except String Expr) := do
    pushScope
    for n in (namePrefixes p.ns).reverse do activateScoped n
    for od in p.openDecls.reverse do
      if let .simple n _ := od then activateScoped n
    tryFinally run popScope
  tryFinally
    (Command.withScope (fun sc => { sc with opts := p.opts, currNamespace := p.ns, openDecls := p.openDecls, levelNames := p.levelNames }) inScope)
    (modify fun s => { s with maxRecDepth := savedDepth })

/-- Does `e` reach one of `bad` through constants that did not exist before the command (`pre`)? A piece that
names its own declaration would otherwise get a proof that rests on itself. -/
partial def reachesCut (env pre : Environment) (bad : NameSet) (e : Expr) : Bool :=
  (go e.getUsedConstants.toList {}).1
where
  go : List Name → NameSet → Bool × NameSet
    | [], seen => (false, seen)
    | c :: cs, seen =>
      if seen.contains c || pre.contains c then go cs seen
      else if bad.contains c then (true, seen)
      else
        let seen := seen.insert c
        let more := match env.find? c with
          | some (.thmInfo v) => v.type.getUsedConstants.toList ++ v.value.getUsedConstants.toList
          | some (.defnInfo v) => v.type.getUsedConstants.toList ++ v.value.getUsedConstants.toList
          | some (.opaqueInfo v) => v.type.getUsedConstants.toList ++ v.value.getUsedConstants.toList
          | some ci => ci.type.getUsedConstants.toList
          | none => []
        match go more seen with
        | (true, seen) => (true, seen)
        | (false, seen) => go cs seen

structure Cfg where
  budget    : Nat
  maxMB     : Nat
  maxPieces : Nat
  /-- have Lean's kernel check each piece's proof against its statement as soon as it is made -/
  kernel    : Bool

structure Drive where
  n          : Nat
  errors     : Bool
  finished   : Bool := false
  values     : Array (Name × Expr) := #[]
  pending    : Option Pending := none
  cmdsHere   : Nat := 0
  piecesHere : Nat := 0
  redone     : Nat := 0

abbrev DriveM := StateT Drive Frontend.FrontendM

def fget : Frontend.FrontendM Frontend.State := get
def fmodify (f : Frontend.State → Frontend.State) : Frontend.FrontendM Unit := modify f

/-- Elaborates one piece. Its proof, or why there is none. -/
def runPiece (cfg : Cfg) (p : Piece) (pre : Environment) (bad : NameSet) : Frontend.FrontendM (Except String Expr) := do
  cutQueue.set #[]
  cutDepth.set 1    -- the piece's script is the outermost sequence; sequences inside its steps are not cut
  cutInTheorem.set true
  let r ← tryFinally (Frontend.runCommandElabM (pieceCmd p)) (cutDepth.set 0)
  let st ← fget
  let msgs := st.commandState.messages
  let texts ← msgs.toList.mapM (·.toString)
  fmodify fun s => { s with commandState := { s.commandState with messages := {}, infoState := { enabled := false } } }
  let firstError := (msgs.toList.zip texts).find? (·.1.severity matches .error) |>.map (·.2)
  match r with
  | .error e => return .error (firstError.getD e)
  | .ok v =>
    if let some t := firstError then return .error t
    let env := st.commandState.env
    if reachesCut env pre bad v then
      return .error "its proof would rest on the declaration it belongs to"
    if cfg.kernel then
      let some ci := env.find? p.axName | return .error "its statement is gone"
      match Kernel.check env {} v with
      | .error _ => return .error "Lean's kernel rejects its proof"
      | .ok ty =>
        match Kernel.isDefEq env {} ty ci.type with
        | .ok true => pure ()
        | _ => return .error "Lean's kernel finds that its proof proves something else"
    for t in texts do IO.eprint t
    return .ok v

/- Lean's per-declaration snapshots.

   For every declaration Lean keeps a private copy of the whole environment as it stood just after it
   (`Environment.localRealizationCtxMap`, filled by `enableRealizationsForConst`), so that helper constants derived
   from the declaration later ("realizations": equation lemmas, splitters, induction principles) come out the same
   whichever thread asks first. Each snapshot holds its own array of every extension's state: about 8 KB per
   declaration, which is where a file's memory and the size of the saved state go (measured: of 9.2 KB of state per
   one-line theorem, the kernel's part is 0.9 KB and the extensions' 0.6 KB; this map reaches the rest).

   Here commands run one after another in one thread, so the snapshots of THEOREMS are dropped: nothing is derived
   from a theorem the way equation lemmas are derived from a definition, and for the cached values that are
   (`Meta.realizeValue`) Lean's own documented fallback applies: without a snapshot the value is computed in the
   current environment. Should something ask to realize a *constant* for a theorem whose snapshot is gone, Lean
   reports an error ("enableRealizationsForConst must be called ... first") and the file fails here; it does not
   silently do something else. Definitions, inductive types, structures, instances keep their snapshots.
   FRUGAL_KEEP_SNAPSHOTS=1 turns this off.

   The fields are private, so the environment is looked at through a structure of the same shape; this depends
   on the order of `Lean.Environment`'s fields in this version of Lean (4.33-4.34). -/
structure EnvFields where
  base : NonScalar
  serverBaseExts : NonScalar
  checked : NonScalar
  asyncConstsMap : NonScalar
  asyncCtx : NonScalar
  importRealizationCtx : NonScalar
  localRealizationCtxMap : NonScalar
  allRealizations : NonScalar
  isExporting : Bool

unsafe def dropTheoremSnapshotsImpl (env : Environment) : Environment × Nat :=
  let f : EnvFields := unsafeCast env
  let m : NameMap NonScalar := unsafeCast f.localRealizationCtxMap
  let m' := m.foldl (init := m) fun acc n _ =>
    match env.find? n with
    | some (.thmInfo _) => acc.erase n
    | _ => acc
  if m'.size == m.size then (env, m.size)
  else (unsafeCast { f with localRealizationCtxMap := unsafeCast m' }, m'.size)

/-- The environment without the snapshots of its theorems, and how many snapshots are left. -/
@[implemented_by dropTheoremSnapshotsImpl]
opaque dropTheoremSnapshots (env : Environment) : Environment × Nat

initialize dropSnapshots : IO.Ref Bool ← IO.mkRef true
/-- the command count at which the snapshots are looked through again: each look costs time in proportion to
the snapshots kept, so the next one comes after a quarter as many commands as were kept (at least 32) -/
initialize nextDrop : IO.Ref Nat ← IO.mkRef 0

/-- Runs the next command of the file. If its declaration was cut, its pieces become `pending`. -/
def stepCommand (cut : Bool) : DriveM Unit := do
  let pre ← fget
  cutQueue.set #[]
  cutDepth.set 0
  cutOn.set cut
  cutInTheorem.set false
  let finished ← Frontend.processCommand
  let st ← fget
  let msgs := st.commandState.messages
  let texts ← msgs.toList.mapM (·.toString)
  fmodify fun s => { s with
    commands := #[],
    commandState := { s.commandState with messages := {}, infoState := { enabled := false } } }
  -- a cut whose placeholder is not in the environment was undone with it (an `example`, a branch that failed)
  let queue := (← cutQueue.get).filter (st.commandState.env.contains ·.axName)
  cutQueue.set #[]
  cutOn.set true
  modify fun d => { d with n := d.n + 1, finished, cmdsHere := d.cmdsHere + 1 }
  if (← dropSnapshots.get) && (← get).n ≥ (← nextDrop.get) then
    let (env, kept) := dropTheoremSnapshots (← fget).commandState.env
    fmodify fun s => { s with commandState := { s.commandState with env } }
    nextDrop.set ((← get).n + max 32 (kept / 4))
  if queue.isEmpty || msgs.hasErrors then
    for t in texts do IO.eprint t
    if msgs.hasErrors then modify fun d => { d with errors := true }
  else
    modify fun d => { d with pending := some {
      preCmd := pre.commandState, preParser := pre.parserState, queue, valuesAt := d.values.size,
      cuts := queue.map (·.axName), held := texts.toArray } }

/-- Elaborates the pending pieces. False if it stopped for the budget with pieces left. -/
partial def drain (cfg : Cfg) : DriveM Bool := do
  let d ← get
  let some pd := d.pending | return true
  if h : 0 < pd.queue.size then
    if d.piecesHere ≥ cfg.maxPieces then return false
    if cfg.maxMB > 0 && d.piecesHere + d.cmdsHere > 0 then
      if (← residentMB) > cfg.maxMB then return false
    let p := pd.queue[0]
    let waiting := pd.queue.extract 1 pd.queue.size
    -- the cuts of this command that have a proof already, and this one: none may come back in this proof
    let bad := pd.cuts.foldl (init := ({} : NameSet)) fun s c =>
      if waiting.any (·.axName == c) then s else s.insert c
    let t0 ← IO.monoMsNow
    let r ← runPiece cfg p pd.preCmd.env bad
    if (← cutLog.get) then
      -- for the log only: what `ps` says this process holds (mapped files included), where /proc is missing
      let rss ← try
          let out ← IO.Process.output { cmd := "ps", args := #["-o", "rss=", "-p", toString (← IO.Process.getPID)] }
          pure (out.stdout.trimAscii.toString.toNat?.getD 0 / 1024)
        catch _ => pure 0
      IO.eprintln s!"frugal: piece {p.axName} from step {p.start / 2 + 1}: {(← IO.monoMsNow) - t0} ms; process holds {rss} MB"
    match r with
    | .ok v =>
      let env := (← fget).commandState.env
      let more := (← cutQueue.get).filter (env.contains ·.axName)
      cutQueue.set #[]
      modify fun d => { d with
        values := d.values.push (p.axName, v), piecesHere := d.piecesHere + 1,
        pending := some { pd with queue := waiting ++ more, cuts := pd.cuts ++ more.map (·.axName) } }
      drain cfg
    | .error why =>
      cutQueue.set #[]
      let first := ((why.splitOn "\n").filter (· != "")).headD ""
      IO.eprintln s!"frugal: piece {p.axName} failed ({first}); compiling {p.declName} again without cuts"
      fmodify fun s => { s with commandState := pd.preCmd, parserState := pd.preParser, cmdPos := pd.preParser.pos, commands := #[] }
      modify fun d => { d with
        n := d.n - 1, cmdsHere := d.cmdsHere - 1, values := d.values.extract 0 pd.valuesAt, pending := none, redone := d.redone + 1 }
      stepCommand (cut := false)
      return true
  else
    for t in pd.held do IO.eprint t
    modify fun d => { d with pending := none }
    return true

/-- Runs commands (and their pieces) until the file ends (true) or the budget is passed (false). -/
partial def drive (cfg : Cfg) : DriveM Bool := do
  unless (← drain cfg) do return false
  let d ← get
  if d.finished then return true
  if d.cmdsHere ≥ cfg.budget then return false
  if cfg.maxMB > 0 && d.n % 8 == 7 then
    if (← residentMB) > cfg.maxMB then return false
  stepCommand (cut := true)
  drive cfg

/- ## Writing the module -/

@[extern "lean_environment_add"]
opaque kernelEnvAdd (env : Kernel.Environment) (cinfo : ConstantInfo) : Kernel.Environment

@[extern "lean_elab_environment_update_base_after_kernel_add"]
opaque envWithKernelEnv (env : Environment) (kenv : Kernel.Environment) (decl : Declaration) : Environment

/-- Writes the compiled module with every `._cut_<k>` placeholder turned into a theorem with the same name,
universe parameters and statement, and the piece's proof as its value. No such axiom is written.

Done on the environment and not on the list `mkModuleData` returns, because Lean derives more than the list of
constants from the kernel environment at this point (since 4.3x: the precomputed "axioms used by each
declaration", which `#print axioms` in an importing file reads instead of walking the proofs). The two `extern`s
are the functions Lean's own kernel bridge calls: `Kernel.Environment.add` (insert a constant, here over the
axiom of the same name) and `Environment.updateBaseAfterKernelAdd` (make that kernel environment the checked
one). The working environment is not changed. -/
def writeModuleWith (env : Environment) (fname : System.FilePath) (values : Array (Name × Expr)) : IO Unit := do
  if values.isEmpty then
    writeModule env fname
    return
  let kenv := env.toKernelEnv
  let mut kenv' := kenv
  for (name, value) in values do
    match kenv.find? name with
    | some (.axiomInfo a) =>
      kenv' := kernelEnvAdd kenv' (.thmInfo { name, levelParams := a.levelParams, type := a.type, value, all := [name] })
    | _ => throw <| IO.userError s!"frugal: {name} is not a placeholder of this module"
  let have_ : NameSet := values.foldl (init := {}) fun s (n, _) => s.insert n
  let left : Array Name := kenv.constants.foldStage2 (fun (acc : Array Name) n c =>
    if c matches .axiomInfo _ then (if isCutName n && !have_.contains n then acc.push n else acc) else acc) #[]
  unless left.isEmpty do
    throw <| IO.userError s!"frugal: placeholders without a proof: {left}"
  let dummy : Declaration := .axiomDecl { name := `_frugal.none, levelParams := [], type := mkSort Level.zero, isUnsafe := false }
  writeModule (envWithKernelEnv env kenv' dummy) fname


structure Args where
  file    : Option String := none
  olean   : Option System.FilePath := none
  ilean   : Option System.FilePath := none
  cFile   : Option System.FilePath := none
  setup   : Option System.FilePath := none
  module  : Option Name := none
  defs    : Array String := #[]

partial def parseArgs : List String → Args → Args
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
    else if ["-R", "-j", "-t", "-T", "-M", "-s", "-b", "--plugin", "--load-dynlib", "--threads", "--tstack", "--memory", "--timeout", "--trust", "--root"].contains x then
      parseArgs (r.drop 1) a   -- options of `lean` that take a value: skip the value too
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
  let maxPieces ← envNat "FRUGAL_MAX_PIECES" (10 ^ 15)
  let steps ← envNat "FRUGAL_CUT_STEPS" 2000
  cutSteps.set steps
  cutMinRest.set (← envNat "FRUGAL_CUT_MIN_REST" (max 1 (steps / 4)))
  cutLog.set ((← IO.getEnv "FRUGAL_CUT_LOG") == some "1")
  let cfg : Cfg := { budget, maxMB, maxPieces, kernel := (← IO.getEnv "FRUGAL_CUT_KERNEL") != some "0" }
  let input ← IO.FS.readFile file
  enableInitializersExecution
  cutDefs.set ((← IO.getEnv "FRUGAL_CUT_DEFS") == some "1")
  dropSnapshots.set ((← IO.getEnv "FRUGAL_KEEP_SNAPSHOTS") != some "1")
  if (← IO.getEnv "FRUGAL_PLAIN_SEQ") != some "0" then
    installPlainSequences
    if steps > 0 then installDeclarationNote
  initSearchPath (← findSysroot)
  let inputCtx := Parser.mkInputContext input file
  let countFile := stateFile.addExtension "n"
  let mut links : Nat := 0
  if (← countFile.pathExists) then
    links := (← IO.FS.readFile countFile).trimAscii.toString.toNat!
  -- the links are only needed while the file is being compiled; they go when it ends, well or badly
  let dropState : IO Unit := do
    for g in [1:links+2] do
      try IO.FS.removeFile (link stateFile g) catch _ => pure ()
    for ext in ["n", "deps"] do
      try IO.FS.removeFile (stateFile.addExtension ext) catch _ => pure ()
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
      pure ({ cmdState, parserState, done := 0, initModIdxs := getRegularInitAttrModIdxs env, source := hash input }, #[])
  if links > 0 && start.source != hash input then
    -- left behind by a run on another version of this file: start again from nothing
    IO.eprintln "frugal: the saved state belongs to another text of this file; dropped, starting again"
    dropState
    return 75
  cutNext.set start.nextCut
  let d0 : Drive := { n := start.done, errors := start.errors, finished := start.finished, values := start.values, pending := start.pending, redone := start.redone }
  let ((finished, d), st) ← ((drive cfg).run d0).run { inputCtx }
    |>.run { commandState := start.cmdState, parserState := start.parserState, cmdPos := start.parserState.pos }
  let (n, errors) := (d.n, d.errors)
  let cutNote := if d.values.isEmpty && d.pending.isNone && d.redone == 0 then "" else
    s!", {d.values.size} pieces done" ++ (match d.pending with | some pd => s!", {pd.queue.size} waiting" | none => "") ++
    (if d.redone > 0 then s!", {d.redone} declaration(s) compiled again without cuts" else "")
  if !finished then
    save stateFile (links + 1) earlier { start with
      cmdState := st.commandState, parserState := st.parserState, done := n, errors,
      values := d.values, pending := d.pending, nextCut := (← cutNext.get), finished := d.finished, redone := d.redone }
    IO.eprintln s!"frugal: paused after {n} commands{cutNote}"
    return 75
  IO.eprintln s!"frugal: finished, {n} commands, {links + 1} process(es){cutNote}"
  if errors then
    dropState
    return 1
  let env := st.commandState.env
  if let some olean := args.olean then
    writeModuleWith env olean d.values
  if let some ilean := args.ilean then
    -- the editor index: not made (nothing in the pipeline reads it), but Lake expects the file
    IO.FS.writeFile ilean "{\"version\":4,\"module\":\"\",\"directImports\":[],\"references\":{},\"decls\":{}}"
  if let some c := args.cFile then
    let data ← Compiler.LCNF.emitC mainModule |>.toIO' { fileName := file, fileMap := default } { env }
    IO.FS.writeFile c data
  dropState
  return 0
