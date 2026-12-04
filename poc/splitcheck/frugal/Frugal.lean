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

One enormous term (see "A large term, elaborated in a scope of its own" and "A large bracketed term, parsed only
when the elaborator reaches it"); both off by default, and then nothing of it is installed:
FRUGAL_TERM_BYTES=n (a term whose source text is at least n bytes and whose expected type is known and closed is
elaborated in a nested scope; inside the body of a theorem a proof becomes an auxiliary theorem
`<decl>._term_<k>`), FRUGAL_LAZY_BYTES=n (the parser skips every `( … )` and `⟨ … ⟩` of at least n bytes; it is
parsed when the elaborator reaches it; use it together with FRUGAL_TERM_BYTES, at the same value or larger),
FRUGAL_TERM_LOG=1 (say where each scope was made or abandoned). A command that reports an error while either is
on is run again without them, so messages are the ones stock gives.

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
  /-- see `Drive.localDepth` -/
  localDepth  : Option Nat := none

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

/-- The base address a compacted file (`.olean`, a state link) is laid out for: the little-endian word at byte 0x50
of its header, after "olean", the format version and flags, the Lean version (33 bytes) and the build hash
(40 bytes). Every pointer inside the file is relative to it, and a file loaded beside others must not claim an
address range any of them claims. -/
def headerBase (p : System.FilePath) : IO UInt64 := do
  let h ← IO.FS.Handle.mk p .read
  let b ← h.read 0x58
  unless b.size == 0x58 && b.extract 0 5 == "olean".toUTF8 do
    throw <| IO.userError s!"frugal: {p} does not start like a compacted file"
  let mut v : UInt64 := 0
  for i in [0:8] do
    v := v ||| ((b.get! (0x50 + i)).toUInt64 <<< (8 * i).toUInt64)
  return v

/- The address a link is laid out for comes from a hash of the key it is saved under. On 12-03 the 20th link of a
   ten-million-theorem file drew a range that overlapped one of the imported modules', so it could never be read
   back, and the compile was lost after 3.7 hours. So each link is checked against every file it will be loaded
   beside, and saved again under another key while it overlaps one. (FRUGAL_TEST_ADDR_CLASH=g: test only, treat
   the first key of link g as overlapping.) -/
unsafe def save (file : System.FilePath) (g : Nat) (earlier : Array CompactedRegion) (s : Saved) : IO Unit := do
  let regions := s.cmdState.env.header.regions
  IO.FS.writeFile (file.addExtension "deps") (toJson (groupRegions (regions.map (·.filePath)))).compress
  let others ← (regions ++ earlier).mapM fun r => do
    let b ← headerBase r.filePath
    pure (b, b + r.size.toUInt64, r.filePath)
  let clash := (← IO.getEnv "FRUGAL_TEST_ADDR_CLASH").bind (·.toNat?) == some g
  for k in [0:64] do
    -- the key fixes the address a link is mapped at, so every link gets its own
    let key := if k == 0 then Name.mkNum `_frugal g else Name.mkNum (Name.mkNum `_frugal g) k
    let compactor ← CompactedRegion.save (link file g) key s (regions ++ earlier) none (allowClosures := true)
    Runtime.forget compactor
    let a ← headerBase (link file g)
    let e := a + (← (link file g).metadata).byteSize
    let hit := if clash && k == 0 then some (a, e, link file g) else others.find? fun (b, f, _) => a < f && b < e
    match hit with
    | none =>
      if k > 0 then IO.eprintln s!"frugal: link {g} saved under key {k}, clear of every file it is loaded beside"
      IO.FS.writeFile (file.addExtension "n") (toString g)
      return
    | some (b, f, p) =>
      IO.eprintln s!"frugal: link {g} under key {k} would claim {a}..{e}, overlapping {p} at {b}..{f}; saving it again under another key"
  throw <| IO.userError s!"frugal: no key in 64 gives link {g} an address range clear of the files it is loaded beside"

/- Reading the links back: a link that cannot be read (an overlap left by an older version of this program, a
   damaged file) costs that link and the ones after it, not the compile. The state goes back to the last link that
   reads, the rest are removed, and the work since is done again. Returns the state, the links read, and how many. -/
unsafe def load (file : System.FilePath) (n : Nat) : IO (Saved × Array CompactedRegion × Nat) := do
  let arts : Array ModuleArtifacts ← IO.ofExcept (Json.parse (← IO.FS.readFile (file.addExtension "deps")) >>= fromJson?)
  let deps ← mapRegions arts
  let mut links : Array CompactedRegion := #[]
  let mut last : Option Saved := none
  for g in [1:n+1] do
    match ← (CompactedRegion.read (α := Saved) (link file g) (deps ++ links)).toBaseIO with
    | .ok (s, region) =>
      links := links.push region
      last := some s
    | .error ex =>
      IO.eprintln s!"frugal: link {g} of {n} cannot be read ({ex}); going back to link {g - 1}"
      for h in [g:n+1] do
        try IO.FS.removeFile (link file h) catch _ => pure ()
      IO.FS.writeFile (file.addExtension "n") (toString (g - 1))
      break
  let some s := last | throw <| IO.userError "frugal: no saved state that can be read"
  withImporting do
    Lean.runInitAttrsForModules s.cmdState.env s.initModIdxs {}
  enableInitializersExecution
  IO.eprintln s!"frugal: carried on from link {links.size}, {s.done} commands done before"
  return (s, links, links.size)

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
  | .node _ k args =>
    if k == `Frugal.lazy then
      -- a bracket the parser skipped (see "parsed only when the elaborator reaches it"): its identifiers are
      -- read off the text, generously (every word, every dotted prefix)
      match args.getD 0 Syntax.missing with
      | Syntax.atom (SourceInfo.original lead p _ q) _ => words lead.str p.byteIdx q.byteIdx m
      | _ => m
    else args.foldl (fun m a => noteIdents j a m) m
  | _ => m
where
  words (src : String) (p q : Nat) (m : Std.HashMap Name Nat) : Std.HashMap Name Nat := Id.run do
    let mut m := m
    let mut n := Name.anonymous      -- the dotted name read so far
    let mut w := ""                  -- its current component
    for c in (Substring.Raw.mk src ⟨p⟩ ⟨q⟩).toString.toList ++ [' '] do
      if isIdRest c then
        w := w.push c
      else
        if w != "" then
          n := .str n w; m := m.insert n j; w := ""
        unless c == '.' do n := Name.anonymous
    return m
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

/- ## A large bracketed term, parsed only when the elaborator reaches it

   Lean parses a whole command before it elaborates any of it, and the parser needs about 13 KB of memory per
   leaf of a large term (360 times the source text): for the conjunct tree that is more than the elaborator
   needs. So with FRUGAL_LAZY_BYTES=n the text of every `( … )` and `⟨ … ⟩` of at least n bytes is skipped by
   the parser: the syntax tree gets a small placeholder that only knows where the text is. When the elaborator
   reaches the placeholder, that text is parsed (its own large brackets are placeholders again) and elaborated,
   normally in a scope of its own (above), and its syntax is dropped. So neither the syntax tree nor the
   elaboration state of the whole term ever exists.

   How: `scanBrackets` matches the brackets of the file once, at text level (comments, strings, characters
   skipped). `lazyCategoryParserFn` is put where Lean keeps "the parser of a syntax category" (a global the
   environment reads when it is made): for the category `term`, at the start of such a bracket, outside
   quotations, it pushes the placeholder, jumps to the closing bracket, and lets the trailing parsers
   (application, projection, infix operators) go on. `elabLazy` parses the text with Lean's own parser, limited
   to that stretch of the input, and elaborates the result with the expected type it was given.

   What sees syntax before it is elaborated sees a placeholder instead of the bracket. Known places and what is
   done: implicit lambdas (the placeholder is a `no_implicit_lambda%` node, so the decision is taken on the
   real syntax); the analysis of operator trees (`binop%` and relatives look through parentheses: `openOps`
   parses the placeholders in exactly the positions that analysis visits, before it runs); quotations (never
   lazy). Anything else that needs the real syntax (a pattern, a binder, a nested `(← …)`) fails, and a
   command that reports any error is run again with all of this off (`stepCommand`), so errors are stock's. -/

/-- smallest bracket (bytes) that is parsed lazily; 0 = never -/
initialize lazyBytes   : IO.Ref Nat ← IO.mkRef 0
/-- start of a large bracket ↦ the position after its closing bracket (byte offsets in the file) -/
initialize lazyRegions : IO.Ref (Std.HashMap Nat Nat) ← IO.mkRef {}
/-- off while a command is run again after an error -/
initialize lazyOn      : IO.Ref Bool ← IO.mkRef false
/-- placeholders parsed so far -/
initialize lazyCount   : IO.Ref Nat ← IO.mkRef 0

/-- Matches `( )` and `⟨ ⟩` over the whole text; returns the pairs of at least `min` bytes. Comments, string and
character literals and `«…»` names are skipped. A closing bracket of the wrong kind empties the stack: nothing
around it becomes a region. -/
def scanBrackets (input : String) (min : Nat) : Std.HashMap Nat Nat := Id.run do
  let b := input.toUTF8
  let n := b.size
  let mut regions : Std.HashMap Nat Nat := {}
  let mut stack : Array (Nat × Bool) := #[]   -- (start, is ⟨)
  let mut i := 0
  let mut prevIdent := false                  -- the previous byte could end an identifier (then `'` is a prime)
  while i < n do
    let c := b[i]!
    let mut wasIdent := false
    if c == 45 && i + 1 < n && b[i+1]! == 45 then               -- "--": to the end of the line
      while i < n && b[i]! != 10 do i := i + 1
    else if c == 47 && i + 1 < n && b[i+1]! == 45 then          -- "/-" … "-/", nested
      let mut depth := 1
      i := i + 2
      while i < n && depth > 0 do
        if b[i]! == 47 && i + 1 < n && b[i+1]! == 45 then depth := depth + 1; i := i + 2
        else if b[i]! == 45 && i + 1 < n && b[i+1]! == 47 then depth := depth - 1; i := i + 2
        else i := i + 1
    else if c == 34 then                                         -- a string: to the closing quote
      i := i + 1
      while i < n && b[i]! != 34 do
        i := if b[i]! == 92 then i + 2 else i + 1
      i := i + 1
    else if c == 39 && !prevIdent then                           -- a character literal: 'x', '\n', '\'' …
      if i + 2 < n && b[i+1]! == 92 then
        i := i + 3
        while i < n && b[i]! != 39 && b[i]! != 10 do i := i + 1
        i := i + 1
      else
        -- one character (1 to 4 bytes), then the closing quote; anything else: not a literal, go on
        let len := if i + 1 < n then (if b[i+1]! < 128 then 1 else if b[i+1]! < 224 then 2 else if b[i+1]! < 240 then 3 else 4) else 1
        if i + 1 + len < n && b[i+1+len]! == 39 then i := i + len + 2 else i := i + 1
    else if c == 194 && i + 1 < n && b[i+1]! == 171 then         -- «name»
      i := i + 2
      while i + 1 < n && !(b[i]! == 194 && b[i+1]! == 187) do i := i + 1
      i := i + 2
    else if c == 40 then
      stack := stack.push (i, false); i := i + 1
    else if c == 226 && i + 2 < n && b[i+1]! == 159 && b[i+2]! == 168 then    -- ⟨
      stack := stack.push (i, true); i := i + 3
    else if c == 41 || (c == 226 && i + 2 < n && b[i+1]! == 159 && b[i+2]! == 169) then  -- ) or ⟩
      let angle := c != 41
      let stop := if angle then i + 3 else i + 1
      match stack.back? with
      | some (start, a) =>
        if a == angle then
          stack := stack.pop
          if stop - start ≥ min then regions := regions.insert start stop
        else
          stack := #[]
      | none => pure ()
      i := stop
    else
      wasIdent := (c ≥ 48 && c ≤ 57) || (c ≥ 65 && c ≤ 90) || (c ≥ 97 && c ≤ 122) || c == 95 || c == 39 || c ≥ 128
      i := i + 1
    prevIdent := wasIdent
  return regions

@[noinline] unsafe def lazyStopAt (pos : Nat) : Option Nat := unsafeBaseIO do
  if !(← lazyOn.get) then return none
  return (← lazyRegions.get)[pos]?

def isLazyNode (stx : Syntax) : Bool :=
  stx.isOfKind ``Lean.Parser.Term.noImplicitLambda && stx[1].isOfKind `Frugal.lazy

open Lean.Parser in
unsafe def lazyCategoryParserFn (orig : CategoryParserFn) : CategoryParserFn := fun catName ctx s =>
  if catName != `term || ctx.quotDepth != 0 then orig catName ctx s else
  match lazyStopAt s.pos.byteIdx with
  | none => orig catName ctx s
  | some stop =>
    if stop > ctx.endPos.byteIdx then orig catName ctx s else
    let p := s.pos
    let q : String.Pos.Raw := ⟨stop⟩
    let s1 := whitespace ctx (s.setPos q)
    if s1.hasError then orig catName ctx s else
    let input := ctx.inputString
    let info := SourceInfo.original ⟨input, p, p⟩ p ⟨input, q, s1.pos⟩ q
    let node := Syntax.node .none ``Lean.Parser.Term.noImplicitLambda
      #[Syntax.atom (.synthetic p p) "no_implicit_lambda%", Syntax.node .none `Frugal.lazy #[Syntax.atom info "frugal_lazy%"]]
    let s2 := { s1 with stxStack := s1.stxStack.push node, lhsPrec := maxPrec }
    -- the trailing parsers go on from here, as after any leading term
    match getCategory (parserExtension.getState ctx.env).categories `term with
    | some cat => trailingLoop cat.tables ctx s2
    | none => s2

/-- The real syntax of a placeholder: Lean's term parser on that stretch of the file and nothing after it. -/
def parseLazy (stx : Syntax) : CoreM Syntax := do
  let .atom (.original _ p _ q) _ := stx[1][0] | throwError "frugal: not a lazy term"
  let fm ← getFileMap
  let input := fm.source
  if h : q ≤ input.rawEndPos then
    let ictx := Parser.InputContext.mk input (← getFileName) q h fm
    let env ← getEnv
    let pmctx : Parser.ParserModuleContext :=
      { env, options := ← getOptions, currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls }
    let s := (Parser.categoryParserFnImpl `term).run ictx pmctx (Parser.getTokenTable env)
      { Parser.mkParserState input with pos := p }
    if s.hasError || !s.allErrors.isEmpty then
      throwError "frugal: the text of a lazy term does not parse: {s.toErrorMsg ictx}"
    unless s.pos == q && s.stxStack.size == 1 do
      throwError "frugal: the text of a lazy term is not one term"
    lazyCount.modify (· + 1)
    return s.stxStack.back
  else
    throwError "frugal: a lazy term outside the file"

open Lean.Elab.Term in
def elabLazy : TermElab := fun stx expectedType? => do
  -- reached through `no_implicit_lambda%`: the decision about implicit lambdas is taken now, on the real syntax
  let stx' ← parseLazy (mkNullNode #[mkNullNode, stx])
  let T? := expectedType?.map fun t => if hasNoImplicitLambdaAnnotation t then t.mdataExpr! else t
  withRef stx' <| elabTerm stx' T?

open Lean.Elab.Term in
/-- The analysis of an operator tree (`binop%`, `unop%`, `leftact%`, `rightact%`; `binrel%` runs it on both
sides) looks through parentheses and macros. This walks the same positions and parses the placeholders it
meets, so that the analysis sees what it would have seen. Returns the same object if nothing changed. -/
partial def openOps (s : Syntax) : TermElabM Syntax := do
  if isLazyNode s then
    return ← openOps (← parseLazy s)
  let k := s.getKind
  let inArg (s : Syntax) (i : Nat) : TermElabM Syntax := do
    let a ← openOps s[i]
    return if ptrEq a s[i] then s else s.setArg i a
  if k == ``Lean.Parser.Term.binop || k == ``Lean.Parser.Term.binop_lazy then
    inArg (← inArg s 2) 3
  else if k == ``Lean.Parser.Term.leftact then inArg s 3
  else if k == ``Lean.Parser.Term.rightact then inArg s 2
  else if k == ``Lean.Parser.Term.unop then inArg s 2
  else if k == ``Lean.Parser.Term.paren then
    if hasCDot s[1] (TSyntax.mk s[0][1] : HygieneInfo).getHygieneInfo then return s else inArg s 1
  else
    match (← liftMacroM <| expandMacroImpl? (← getEnv) s) with
    | some (_, s?) =>
      let s' ← liftMacroM <| liftExcept s?
      let s'' ← openOps s'
      return if ptrEq s' s'' then s else s''
    | none => return s
where
  ptrEq (a b : Syntax) : Bool := unsafe ptrAddrUnsafe a == ptrAddrUnsafe b

/- ## A large term, elaborated in a scope of its own

   While one declaration is elaborated Lean keeps, until the declaration ends, everything every sub-term needed:
   the unknowns it created, their assignments, the caches. For a term with a million leaves that is tens of
   gigabytes although the finished term is small. Here a large sub-term whose expected type is known and has no
   unknowns (and whose local context has none) is elaborated in a nested scope: its own level of the
   metavariable context (outer unknowns cannot be assigned from inside), finished completely there (pending
   problems solved, default instances applied, tactic blocks run), and only the closed result leaves the scope;
   the metavariable context and the caches are put back to what they were. Recursion gives the tree.

   The result: a proof inside the body of a theorem becomes an auxiliary theorem `<decl>._term_<n>` over the
   local variables it uses, and the constant applied to them is returned; anything else (a piece of a
   statement, data, a proof inside a definition) is returned as it is, so statements and definitions are the
   terms stock Lean builds. If the scope cannot finish (an error, unknowns left, a `let rec`), everything it did
   is undone and Lean's own elaborator runs on the same syntax as if this code were not there.

   Registered in front of every built-in term elaborator; it looks at the size of the term's source text
   (FRUGAL_TERM_BYTES; 0 = never, the default) and at nothing else of the syntax. -/

/-- smallest source text (bytes) of a term that gets a scope of its own; 0 = never -/
initialize termBytes  : IO.Ref Nat ← IO.mkRef 0
/-- the syntax nodes (addresses) being elaborated in a scope right now: Lean's own elaborator is running on them -/
initialize termActive : IO.Ref (Array USize) ← IO.mkRef #[]
/-- where the body of the theorem being elaborated is in the source (set by `noteDeclaration`) -/
initialize termBody   : IO.Ref (Option (Nat × Nat)) ← IO.mkRef none
/-- scopes finished, of which auxiliary theorems, scopes abandoned -/
initialize termStats  : IO.Ref (Nat × Nat × Nat) ← IO.mkRef (0, 0, 0)
initialize termLog    : IO.Ref Bool ← IO.mkRef false
/-- number of the next auxiliary theorem of this process (a paused run continues from the saved cut counter) -/
initialize termNext   : IO.Ref Nat ← IO.mkRef 0
/-- on while a command that reported an error is run again as stock would run it -/
initialize termOff    : IO.Ref Bool ← IO.mkRef false
/-- commands run again that way -/
initialize termRedone : IO.Ref Nat ← IO.mkRef 0

open Lean.Elab.Term Lean.Meta in
/-- `theorem <decl>._term_<n> : ∀ (the local variables `e` and `T` use), T := fun … => e`, applied to those
variables. None if `e` mentions something that cannot be passed as an argument (the recursion handle). -/
def mkTermTheorem (T e : Expr) : TermElabM (Option Expr) := do
  let lctx ← getLCtx
  let mut used := collectFVars (collectFVars {} T) e
  let mut kept : Array Expr := #[]
  for d in (lctx.foldl (init := #[]) fun acc d => acc.push d).reverse do
    if used.fvarSet.contains d.fvarId then
      if d.isImplementationDetail then return none
      used := collectFVars used (← instantiateMVars d.type)
      if let some v := d.value? then used := collectFVars used (← instantiateMVars v)
      kept := kept.push d.toExpr
  let fvars := kept.reverse
  let type ← instantiateMVars (← mkForallFVars fvars T (usedLetOnly := false))
  let value ← instantiateMVars (← mkLambdaFVars fvars e (usedLetOnly := false))
  if type.hasMVar || type.hasFVar || value.hasMVar || value.hasFVar then return none
  let us := (collectLevelParams (collectLevelParams {} type) value).params.toList
  -- named with a counter of our own: Lean's generator of auxiliary names is shared with `match_<n>` and
  -- `_proof_<n>`, whose numbers must stay what stock gives them
  let some declName ← getDeclName? | return none
  let env ← getEnv
  let mut k ← termNext.get
  while env.contains (Name.str declName s!"_term_{k}") do k := k + 1   -- e.g. after a restart of the process
  termNext.set (k + 1)
  let name := Name.str declName s!"_term_{k}"
  addDecl <| .thmDecl { name, levelParams := us, type, value }
  let mut t := type
  let mut args := #[]
  for x in fvars do
    match t with
    | .forallE _ _ b _ => args := args.push x; t := b
    | .letE _ _ _ b _ => t := b
    | _ => return none
  return some (mkAppN (mkConst name (us.map mkLevelParam)) args)

open Lean.Elab.Term Lean.Meta in
unsafe def termScope : TermElab := fun stx expectedType? => do
  if (← termOff.get) then throwUnsupportedSyntax
  -- our own calls of `elabTerm` on the same term must not count as nesting: Lean's limit stays where it is
  let sameDepth (x : TermElabM Expr) : TermElabM Expr :=
    withTheReader Core.Context (fun c => { c with currRecDepth := c.currRecDepth - 1 }) x
  if isLazyNode stx then
    -- a bracket that was skipped by the parser: parse it now, elaborate the real syntax in its place
    let stx' ← parseLazy stx
    return ← withRef stx' <| sameDepth <| elabTerm stx' expectedType?
  let some p := stx.getPos? | throwUnsupportedSyntax
  let some q := stx.getTailPos? | throwUnsupportedSyntax
  let addr := ptrAddrUnsafe stx
  if (← termActive.get).contains addr then throwUnsupportedSyntax   -- we are inside: now Lean's own elaborator
  if stx.isOfKind ``Lean.Parser.Term.hole || stx.isOfKind ``Lean.Parser.Term.syntheticHole then throwUnsupportedSyntax
  -- an operator tree with lazily parsed brackets in it: parse those its analysis would look into, start again
  let lazyMin ← lazyBytes.get
  if lazyMin > 0 && q.byteIdx - p.byteIdx ≥ lazyMin then
    let k := stx.getKind
    if k == ``Lean.Parser.Term.binop || k == ``Lean.Parser.Term.binop_lazy || k == ``Lean.Parser.Term.unop
        || k == ``Lean.Parser.Term.leftact || k == ``Lean.Parser.Term.rightact then
      let stx' ← openOps stx
      if ptrAddrUnsafe stx' != addr then
        return ← sameDepth <| elabTerm stx' expectedType?
    else if k == ``Lean.Parser.Term.binrel || k == ``Lean.Parser.Term.binrel_no_prop then
      let l ← openOps stx[2]
      let r ← openOps stx[3]
      if ptrAddrUnsafe l != ptrAddrUnsafe stx[2] || ptrAddrUnsafe r != ptrAddrUnsafe stx[3] then
        return ← sameDepth <| elabTerm ((stx.setArg 2 l).setArg 3 r) expectedType?
  let min ← termBytes.get
  if min == 0 then throwUnsupportedSyntax
  let some T := expectedType? | throwUnsupportedSyntax
  if q.byteIdx - p.byteIdx < min then throwUnsupportedSyntax
  if (← read).inPattern then throwUnsupportedSyntax
  let T ← instantiateMVars T
  if T.hasMVar then throwUnsupportedSyntax
  for d in (← getLCtx) do
    if d.type.hasMVar then
      if (← instantiateMVars d.type).hasMVar then throwUnsupportedSyntax
    if let some v := d.value? (allowNondep := true) then
      if v.hasMVar then
        if (← instantiateMVars v).hasMVar then throwUnsupportedSyntax
  let savedCache := (← getThe Meta.State).cache
  let savedTerm ← getThe Term.State
  let pieces := (← cutQueue.get).size
  termActive.modify (·.push addr)
  let r ← try
      let r ← withNewMCtxDepth do
        let e ← Term.withSynthesize (postpone := .no) <| sameDepth <| Term.elabTerm stx (some T)
        let e ← instantiateMVars e
        if e.hasMVar then throwError "frugal: unknowns left in the scope"
        if (← getThe Term.State).letRecsToLift.length != savedTerm.letRecsToLift.length then
          throwError "frugal: a `let rec` in the scope"
        -- a proof in the body of a theorem: its own theorem
        let inBody := match (← termBody.get) with
          | some (a, b) => a ≤ p.byteIdx && q.byteIdx ≤ b
          | none => false
        if inBody && !e.hasSorry then
          if (← isProp T) then
            if (← isDefEq (← inferType e) T) then
              if let some app ← mkTermTheorem T e then
                return (app, true)
        return (e, false)
      pure (some r)
    catch ex =>
      if (← termLog.get) then
        IO.eprintln s!"frugal: scope at {p.byteIdx}..{q.byteIdx} ({stx.getKind}) abandoned: {(← ex.toMessageData.toString).take 120}"
      pure none
    finally termActive.modify (·.pop)
  match r with
  | none =>
    -- undone by the caller (`elabUsingElabFnsAux` restores the state it saved), then Lean's own elaborator runs
    termStats.modify fun (a, b, c) => (a, b, c + 1)
    cutQueue.modify (·.extract 0 pieces)
    throwUnsupportedSyntax
  | some (e, thm) =>
    -- the scope is over: drop what it piled up (the metavariable context was put back by `withNewMCtxDepth`)
    modifyThe Meta.State fun s => { s with cache := savedCache }
    modifyThe Term.State fun s => { s with
      mvarErrorInfos := savedTerm.mvarErrorInfos, mvarArgNames := savedTerm.mvarArgNames,
      syntheticMVars := savedTerm.syntheticMVars }
    termStats.modify fun (a, b, c) => (a + 1, if thm then b + 1 else b, c)
    if (← termLog.get) then
      IO.eprintln s!"frugal: scope at {p.byteIdx}..{q.byteIdx} ({stx.getKind}){if thm then ", auxiliary theorem" else ""}"
    return e

open Lean.Elab.Term in
/-- Puts `termScope` in front of every built-in term elaborator. -/
unsafe def installTermScope : IO Unit := do
  let table ← termElabAttribute.tableRef.get
  let kinds := table.fold (init := #[]) fun acc k _ => acc.push k
  for k in kinds do
    KeyedDeclsAttribute.addBuiltin termElabAttribute k `Frugal.termScope termScope

open Lean.Elab.Term in
/-- Before the header is processed: the parser of categories is ours, the placeholder has an elaborator, and the
brackets of this file are known. -/
unsafe def installLazy (input : String) (min : Nat) : IO Unit := do
  lazyRegions.set (scanBrackets input min)
  let orig ← Parser.categoryParserFnRef.get
  Parser.categoryParserFnRef.set (lazyCategoryParserFn orig)
  KeyedDeclsAttribute.addBuiltin termElabAttribute `Frugal.lazy `Frugal.elabLazy elabLazy
  lazyOn.set true

/-- Runs in front of Lean's elaborator of declarations, only to note whether this one is a `theorem`. -/
unsafe def installDeclarationNote : IO Unit :=
  KeyedDeclsAttribute.addBuiltin Command.commandElabAttribute ``Lean.Parser.Command.declaration `Frugal.noteDeclaration
    (fun stx => do
      let isThm := stx[1].getKind == ``Lean.Parser.Command.theorem
      cutInTheorem.set isThm
      -- where the theorem's body is: `theorem` declId declSig declVal; for `:= term` the term alone
      let val := stx[1][3]
      let body := if val.getKind == ``Lean.Parser.Command.declValSimple then val[1] else val
      termBody.set <| match isThm, body.getPos?, body.getTailPos? with
        | true, some a, some b => some (a.byteIdx, b.byteIdx)
        | _, _, _ => none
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
  /-- the scope depth at which a `local` attribute, notation or instance was declared and is still in force:
  such entries are not written into compiled files, so no part may end while one is (see "Rolling parts") -/
  localDepth : Option Nat := none

abbrev DriveM := StateT Drive Frontend.FrontendM

def fget : Frontend.FrontendM Frontend.State := get
def fmodify (f : Frontend.State → Frontend.State) : Frontend.FrontendM Unit := modify f

/-- Elaborates one piece. Its proof, or why there is none. -/
def runPiece (cfg : Cfg) (p : Piece) (pre : Environment) (bad : NameSet) : Frontend.FrontendM (Except String Expr) := do
  cutQueue.set #[]
  cutDepth.set 1    -- the piece's script is the outermost sequence; sequences inside its steps are not cut
  cutInTheorem.set true
  termBody.set (some (0, 10 ^ 18))   -- a piece is the body of a theorem, all of it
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

partial def anyAtom (p : String → Bool) : Syntax → Bool
  | .atom _ v => p v
  | .node _ _ args => args.any (anyAtom p)
  | _ => false

/-- whether this file is written as a chain of parts (FRUGAL_ROLL=1) -/
initialize rollOn : IO.Ref Bool ← IO.mkRef false

/-- Runs the next command of the file. If its declaration was cut, its pieces become `pending`. -/
def stepCommand (cut : Bool) : DriveM Unit := do
  let pre ← fget
  cutQueue.set #[]
  cutDepth.set 0
  cutOn.set cut
  cutInTheorem.set false
  termBody.set none
  termActive.set #[]
  let mut finished ← Frontend.processCommand
  let mut st ← fget
  if ((← termBytes.get) > 0 || (← lazyBytes.get) > 0) && st.commandState.messages.hasErrors then
    -- An error with term scopes or lazy parsing on: the command is run again without them, from the state
    -- before it, so that what is reported (and what is kept of a declaration with errors) is stock's.
    fmodify fun s => { s with
      commandState := pre.commandState, parserState := pre.parserState, cmdPos := pre.parserState.pos, commands := #[] }
    cutQueue.set #[]
    termOff.set true
    lazyOn.set false
    finished ← Frontend.processCommand
    st ← fget
    termOff.set false
    lazyOn.set ((← lazyBytes.get) > 0)
    termRedone.modify (· + 1)
  let msgs := st.commandState.messages
  let texts ← msgs.toList.mapM (·.toString)
  let depth := st.commandState.scopes.length
  -- `… in <command>` opens a section for that one command only: a `local` inside it ends with the command
  let hasLocal := st.commands.any fun c => !c.isOfKind ``Lean.Parser.Command.in && anyAtom (· == "local") c
  let ld := (← get).localDepth
  let ld' : Option Nat :=
    if hasLocal then some (min depth (ld.getD depth))
    else ld.bind fun l => if depth < l then none else some l
  modify fun d => { d with localDepth := ld' }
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
  let safe := !(← rollOn.get) || (d.pending.isNone && d.localDepth.isNone)
  if d.cmdsHere ≥ cfg.budget && (safe || d.cmdsHere ≥ 2 * cfg.budget) then return false
  if cfg.maxMB > 0 && d.n % 8 == 7 then
    let mb ← residentMB
    if mb > cfg.maxMB && (safe || mb > 2 * cfg.maxMB) then return false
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


/- ## Rolling parts

FRUGAL_ROLL=1. A long file is not kept whole until its end, and no snapshot of everything so far is saved. At each
pause, what was made since the last pause is written as an ordinary compiled module of its own, `M._frugal.p<k>`
(M the file's module), whose imports are the file's imports and the earlier parts. The next process loads the
parts the way Lean loads any library (mapped from disk, not held), and carries on from a small *cursor*: where
in the file, the scopes (namespaces, sections, options, variables, universe names, opened namespaces) and the
name generators. At the end the file's own module M imports every part and holds the last stretch.

Why the parts are exact: Lean writes a module from what was added after its imports (constants and attribute
entries alike), so a part holds what its stretch of the file added, no more and no less. Every process runs with
M as its main module, so `private` names and generated names are the ones one long run gives; a part is saved
under its own name only for its file's address range. Scopes are entered again on resume the way the `namespace`
and `open` commands enter them. `local` entries are never written to compiled files, so a part never ends while
one is in force (`Drive.localDepth`), nor while a cut declaration still has pieces waiting; at the budget the
file goes on to the next point where a part may end, up to twice the budget, and past that saves a snapshot as
before (and stops rolling for the rest of the file).

Memory per process: the budget plus what the loaded parts' pages cost the system (mapped, droppable). Disk: the
parts, which are the compiled output itself. There is no snapshot and no final write of the whole file. -/

def partName (main : Name) (k : Nat) : Name :=
  let s := toString k
  .str (.str main "_frugal") ("p" ++ "".pushn '0' (6 - s.length) ++ s)

/-- the directory a module's compiled file hangs from: `<root>/A/B.olean` for `A.B` -/
def moduleRoot (olean : System.FilePath) (main : Name) : System.FilePath := Id.run do
  let mut r := olean
  for _ in [0:main.components.length] do
    r := r.parent.getD "."
  return r

structure Cursor where
  scopes         : List Command.Scope
  usedQuotCtxts  : NameSet
  nextMacroScope : Nat
  maxRecDepth    : Nat
  ngen           : NameGenerator
  auxDeclNGen    : DeclNameGenerator
  parserState    : Parser.ModuleParserState
  done           : Nat
  errors         : Bool
  parts          : Nat
  source         : UInt64
  nextCut        : Nat
  redone         : Nat
  finished       : Bool
  localDepth     : Option Nat

def cursorFile (state : System.FilePath) : System.FilePath := state.addExtension "cursor"

/-- Saves the cursor relative to the regions of the modules this process loaded (`base`; how many is written to
`<cursor>.base`): the cursor may point into them, and the next process maps the same files, then the new part
after them, at the same addresses. -/
unsafe def saveCursor (state : System.FilePath) (k : Nat) (base : Array CompactedRegion) (c : Cursor) : IO Unit := do
  let f := cursorFile state
  let others ← base.mapM fun r => do
    let b ← headerBase r.filePath
    pure (b, b + r.size.toUInt64)
  for j in [0:64] do
    let key := Name.mkNum (Name.mkNum `_frugal.cursor k) j
    let compactor ← CompactedRegion.save f key c base none (allowClosures := true)
    Runtime.forget compactor
    let a ← headerBase f
    let e := a + (← f.metadata).byteSize
    unless others.any fun (b, g) => a < g && b < e do
      IO.FS.writeFile (f.addExtension "base") (toString base.size)
      return
  throw <| IO.userError "frugal: no key in 64 gives the cursor an address range clear of the files it is loaded beside"

unsafe def loadCursor (state : System.FilePath) (regions : Array CompactedRegion) : IO Cursor := do
  let f := cursorFile state
  let n := (← IO.FS.readFile (f.addExtension "base")).trimAscii.toString.toNat!
  let (c, _) ← CompactedRegion.read (α := Cursor) f (regions.extract 0 n)
  return c

/-- Enters the scopes again in the scoped extensions, as `namespace`, `section` and `open` did: one level per
scope below the outermost, the namespace of each scope that changed it, and every opened namespace. -/
def replayScopes (env : Environment) (scopes : List Command.Scope) : IO Environment := do
  let exts ← scopedEnvExtensionsRef.get
  let mut env := env
  let mut prev : Option Command.Scope := none
  for sc in scopes.reverse do
    if let some p := prev then
      for ext in exts do env := ext.pushScope env
      if sc.currNamespace != p.currNamespace then
        for ext in exts do env := ext.activateScoped env sc.currNamespace
    for od in sc.openDecls do
      if let .simple ns _ := od then
        for ext in exts do env := ext.activateScoped env ns
    prev := some sc
  return env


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
  let termMin ← envNat "FRUGAL_TERM_BYTES" 0
  termBytes.set termMin
  termLog.set ((← IO.getEnv "FRUGAL_TERM_LOG") == some "1")
  if (← IO.getEnv "FRUGAL_PLAIN_SEQ") != some "0" then
    installPlainSequences
    if steps > 0 && termMin == 0 then installDeclarationNote
  let lazyMin ← envNat "FRUGAL_LAZY_BYTES" 0
  lazyBytes.set lazyMin
  if termMin > 0 || lazyMin > 0 then
    installDeclarationNote
    installTermScope
  if lazyMin > 0 then installLazy input lazyMin
  initSearchPath (← findSysroot)
  -- rolling parts: the parts are written beside the file's own compiled module and found from there
  let rolling := (← IO.getEnv "FRUGAL_ROLL") == some "1" && args.olean.isSome
  rollOn.set rolling
  let root := moduleRoot (args.olean.getD ".") mainModule
  if rolling then searchPathRef.modify (root :: ·)
  let inputCtx := Parser.mkInputContext input file
  let countFile := stateFile.addExtension "n"
  let mut links : Nat := 0
  if (← countFile.pathExists) then
    links := (← IO.FS.readFile countFile).trimAscii.toString.toNat!
  -- the links are only needed while the file is being compiled; they go when it ends, well or badly
  let dropState : IO Unit := do
    for g in [1:links+2] do
      try IO.FS.removeFile (link stateFile g) catch _ => pure ()
    for ext in ["n", "deps", "cursor", "cursor.base"] do
      try IO.FS.removeFile (stateFile.addExtension ext) catch _ => pure ()
  let cursorThere ← (cursorFile stateFile).pathExists
  -- the header's imports and the options from the command line and the setup, as a fresh start makes them
  let headerEnv (extra : Array Import) : IO (Option (Environment × Options × Parser.ModuleParserState)) := do
    let mut opts : Options := {}
    for d in args.defs do
      opts ← setOpt opts d
    let (header, parserState, messages) ← Parser.parseHeader inputCtx
    let hdr : HeaderSyntax := header
    let (env, messages) ← match setup? with
      | some setup => do
        setup.dynlibs.forM Lean.loadDynlib
        opts := opts.mergeBy (fun _ _ hOpt => hOpt) setup.options.toOptions
        Elab.processHeaderCore (leakEnv := true) (HeaderSyntax.startPos hdr) (setup.imports?.getD (HeaderSyntax.imports hdr) ++ extra)
          (strictOr setup.isModule (HeaderSyntax.isModule hdr)) opts messages inputCtx 0 setup.plugins setup.name setup.package? setup.importArts
      | none =>
        if extra.isEmpty then do
          let (env, messages) ← processHeader header opts messages inputCtx
          pure (env.setMainModule mainModule, messages)
        else
          Elab.processHeaderCore (leakEnv := true) (HeaderSyntax.startPos hdr) (HeaderSyntax.imports hdr ++ extra)
            (HeaderSyntax.isModule hdr) opts messages inputCtx (mainModule := mainModule)
    for msg in messages.toList do
      IO.eprint (← msg.toString)
    if messages.hasErrors then return none
    return some (env, opts, parserState)
  let mut parts : Nat := 0
  let (start, earlier, readBack) : Saved × Array CompactedRegion × Nat ←
    if links > 0 then
      try load stateFile links
      catch ex => do
        -- not even the first link reads: start again from nothing rather than fail
        IO.eprintln s!"frugal: {ex}; the saved state is dropped, starting again"
        dropState
        return 75
    else if rolling && cursorThere then do
      -- carry on a file written as parts: load the file's imports and every part so far, then the cursor
      let n := (← IO.FS.readFile (stateFile.addExtension "parts")).trimAscii.toString.toNat!
      let extra := (Array.range n).map fun i => ({ module := partName mainModule (i + 1) } : Import)
      let some (env, opts, _) ← headerEnv extra | return 1
      let c ← try loadCursor stateFile env.header.regions
        catch ex => do
          -- a cursor that cannot be read costs the parts too: start again from nothing rather than fail
          IO.eprintln s!"frugal: {ex}; the cursor and parts are dropped, starting again"
          dropState
          try IO.FS.removeFile (stateFile.addExtension "parts") catch _ => pure ()
          return 75
      if c.source != hash input then
        IO.eprintln "frugal: the parts belong to another text of this file; dropped, starting again"
        dropState
        try IO.FS.removeFile (stateFile.addExtension "parts") catch _ => pure ()
        return 75
      parts := c.parts
      let env ← replayScopes env c.scopes
      let cmdState := { Command.mkState env {} opts with
        scopes := c.scopes, usedQuotCtxts := c.usedQuotCtxts, nextMacroScope := c.nextMacroScope,
        maxRecDepth := c.maxRecDepth, ngen := c.ngen, auxDeclNGen := c.auxDeclNGen, infoState := { enabled := false } }
      IO.eprintln s!"frugal: carried on from part {c.parts}, {c.done} commands done before"
      pure ({ cmdState, parserState := c.parserState, done := c.done, errors := c.errors, initModIdxs := getRegularInitAttrModIdxs env,
              source := c.source, nextCut := c.nextCut, redone := c.redone, finished := c.finished, localDepth := c.localDepth }, #[], 0)
    else do
      let some (env, opts, parserState) ← headerEnv #[] | return 1
      let cmdState := { Command.mkState env {} opts with infoState := { enabled := false } }
      pure ({ cmdState, parserState, done := 0, initModIdxs := getRegularInitAttrModIdxs env, source := hash input }, #[], 0)
  links := readBack
  if links > 0 && start.source != hash input then
    -- left behind by a run on another version of this file: start again from nothing
    IO.eprintln "frugal: the saved state belongs to another text of this file; dropped, starting again"
    dropState
    return 75
  cutNext.set start.nextCut
  let d0 : Drive := { n := start.done, errors := start.errors, finished := start.finished, values := start.values, pending := start.pending, redone := start.redone, localDepth := start.localDepth }
  let ((finished, d), st) ← ((drive cfg).run d0).run { inputCtx }
    |>.run { commandState := start.cmdState, parserState := start.parserState, cmdPos := start.parserState.pos }
  let (n, errors) := (d.n, d.errors)
  let cutNote := if d.values.isEmpty && d.pending.isNone && d.redone == 0 then "" else
    s!", {d.values.size} pieces done" ++ (match d.pending with | some pd => s!", {pd.queue.size} waiting" | none => "") ++
    (if d.redone > 0 then s!", {d.redone} declaration(s) compiled again without cuts" else "")
  if !finished && rolling && links == 0 && d.pending.isNone && d.localDepth.isNone then
    -- write what this process made as the next part, then a cursor to carry on from
    let k := parts + 1
    let env := st.commandState.env
    let pname := partName mainModule k
    let ppath := modToFilePath root pname "olean"
    if let some dir := ppath.parent then IO.FS.createDirAll dir
    writeModuleWith (env.setMainModule pname) ppath d.values
    let cs := st.commandState
    saveCursor stateFile k env.header.regions {
      scopes := cs.scopes, usedQuotCtxts := cs.usedQuotCtxts, nextMacroScope := cs.nextMacroScope,
      maxRecDepth := cs.maxRecDepth, ngen := cs.ngen, auxDeclNGen := cs.auxDeclNGen,
      parserState := st.parserState, done := n, errors, parts := k, source := hash input,
      nextCut := (← cutNext.get), redone := d.redone, finished := d.finished, localDepth := d.localDepth }
    IO.FS.writeFile (stateFile.addExtension "parts") (toString k)
    IO.eprintln s!"frugal: paused after {n} commands, part {k} written ({(← ppath.metadata).byteSize / 1048576} MB){cutNote}"
    return 75
  if !finished then
    save stateFile (links + 1) earlier { start with
      cmdState := st.commandState, parserState := st.parserState, done := n, errors,
      values := d.values, pending := d.pending, nextCut := (← cutNext.get), finished := d.finished, redone := d.redone, localDepth := d.localDepth }
    IO.eprintln s!"frugal: paused after {n} commands{cutNote}"
    return 75
  let (scopes, thms, undone) ← termStats.get
  let lazies ← lazyCount.get
  let again ← termRedone.get
  let cutNote := if scopes + undone + lazies + again == 0 then cutNote else
    cutNote ++ s!", {scopes} term scopes ({thms} auxiliary theorems, {undone} abandoned)" ++
      (if lazyMin > 0 then s!", {lazies} brackets parsed lazily" else "") ++
      (if again > 0 then s!", {again} command(s) with errors run again without them" else "")
  IO.eprintln s!"frugal: finished, {n} commands, {links + 1} process(es){cutNote}"
  if errors then
    dropState
    try IO.FS.removeFile (stateFile.addExtension "parts") catch _ => pure ()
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
  try IO.FS.removeFile (stateFile.addExtension "parts") catch _ => pure ()
  if parts > 0 then IO.eprintln s!"frugal: the module imports its {parts} part(s), M._frugal.p000001 .. p{parts}"
  return 0
