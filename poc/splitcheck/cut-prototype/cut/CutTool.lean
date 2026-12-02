/-
Divide-and-conquer elaboration, prototype.

  cut% k            term placeholder for a sub-term that was moved out of the declaration (a sub-proof, or a
                    piece of the statement / of a definition body)
  cut_rest k        tactic placeholder for "the rest of this tactic block"
  cut_record in C   pass 1: elaborate command C with the placeholders in RECORD mode. Each placeholder adds
                    `axiom Cut.goal_k_i : ∀ (local context), goal` (+ `Cut.goal_k_i.arity`, `Cut.goals_k`) and
                    closes its goal with that axiom. Afterwards the environment is rolled back to what it was
                    before C, keeping only the `Cut.*` declarations (so the module can be imported by the pieces
                    and by the final file without a name clash).
  cut_piece k := t       pass 2: elaborate the original sub-term against the recorded goal, add `Cut.aux_k_0`
  cut_piece k => tacs    pass 2: run the rest of the tactic block against ALL recorded goals, add `Cut.aux_k_i`
  cut_link               substitute `Cut.goal_*` axioms by the linked pieces inside pieces that were cut again
  cut_load "x.olean"     copy the `Cut.*` declarations out of an .olean written by a piece process that was started
                         from a snapshot of this same module (`lean --incr-load`)
  (no cut_record)        pass 3: the placeholders elaborate to `Cut.lnk_k_i ctx` / `Cut.aux_k_i ctx`

Everything that could be wrong (goal with metavariables, missing piece, goal mismatch) is an error: the
kernel sees ordinary theorems only.
-/
import Lean.Elab.Command
import Lean.Elab.Tactic.Basic
import Lean.Elab.SyntheticMVars
import Lean.Elab.BuiltinNotation
import Lean.Util.CollectLevelParams
open Lean Meta Elab Term Command Tactic

namespace Cut

register_option cut.record : Bool := { defValue := false, descr := "placeholders record their goal" }
register_option cut.auxDecls : Bool := { defValue := false, descr := "pass the recursion handles (the declaration itself, `where`/`let rec` functions) to the pieces as hypotheses" }

/-- Names of the `Cut.*` declarations added while `cut_record in` runs. -/
initialize recorded : IO.Ref (Array Name) ← IO.mkRef #[]

/-- Used by CutAuto (must live in an imported module): (start of the outermost command being elaborated,
start of the declaration inside it, its end). -/
initialize cmdRange : IO.Ref (Option (String.Pos.Raw × String.Pos.Raw × String.Pos.Raw)) ← IO.mkRef none

def goalName (k i : Nat) : Name := (`Cut).str s!"goal_{k}_{i}"
def auxName (k i : Nat) : Name := (`Cut).str s!"aux_{k}_{i}"
def lnkName (k i : Nat) : Name := (`Cut).str s!"lnk_{k}_{i}"
def countName (k : Nat) : Name := (`Cut).str s!"goals_{k}"
def arityName (k i : Nat) : Name := (goalName k i).str "arity"

def addNat (n : Name) (v : Nat) : CoreM Unit := do
  addDecl <| .defnDecl { name := n, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit v,
                         hints := .abbrev, safety := .safe }
  recorded.modify (·.push n)

def getNat (n : Name) : CoreM Nat := do
  let some (.defnInfo d) := (← getEnv).find? n | throwError "cut: {n} not found"
  let some v := d.value.rawNatLit? | throwError "cut: {n} is not a literal"
  return v

/-- The visible local hypotheses, in order (implementation details such as the recursion handle are left out). -/
def ctxFVars : MetaM (Array Expr) := do
  let mut r := #[]
  let aux := cut.auxDecls.get (← getOptions)
  for d in (← getLCtx) do
    if !d.isImplementationDetail || (aux && d.isAuxDecl) then r := r.push d.toExpr
  return r

/-- Of the local hypotheses, those that are arguments of a constant of type `ty = ∀/let ctx, T`. -/
def argsFor (ty : Expr) (fvars : Array Expr) : MetaM (Array Expr) := do
  let mut t := ty
  let mut args := #[]
  for x in fvars do
    match t.consumeMData with
    | .forallE _ _ b _ => args := args.push x; t := b
    | .letE _ _ _ b _ => t := b
    | _ => throwError "cut: the recorded goal has fewer binders than the local context here"
  return args

def isGoalName : Name → Bool
  | .str `Cut s => s.startsWith "goal_"
  | _ => false

/-- Pass 1: add `axiom Cut.goal_k_i : ∀ ctx, T` and return `Cut.goal_k_i ctx`.
If the goal mentions the placeholder of another cut (a piece of the statement that is not elaborated yet),
nothing is recorded and the result is `sorry`: the skeleton is elaborated again once those pieces exist. -/
def recordGoal (k i : Nat) (T : Expr) : MetaM Expr := do
  let T ← instantiateMVars T
  let fvars ← ctxFVars
  let ty ← instantiateMVars (← mkForallFVars fvars T (usedLetOnly := false))
  if ty.hasExprMVar then throwError "cut {k}: the goal or its context contains metavariables{indentExpr T}"
  if ty.hasLevelMVar then throwError "cut {k}: the goal or its context contains universe metavariables{indentExpr T}"
  if ty.hasFVar then throwError "cut {k}: the goal depends on a hidden local variable{indentExpr T}"
  if (ty.find? fun e => e.isConst && isGoalName e.constName!).isSome then
    return ← mkSorry T (synthetic := true)
  let us := (collectLevelParams {} ty).params.toList
  let name := goalName k i
  match (← getEnv).find? name with
  | some ci => unless ci.type == ty do throwError "cut {k}: recorded twice with different goals"
  | none =>
    addDecl <| .axiomDecl { name, levelParams := us, type := ty, isUnsafe := false }
    recorded.modify (·.push name)
    addNat (arityName k i) fvars.size
  return mkAppN (mkConst name (us.map mkLevelParam)) (← argsFor ty fvars)

def findPiece? (k i : Nat) : CoreM (Option ConstantInfo) := do
  let env ← getEnv
  return (env.find? (lnkName k i)).orElse (fun _ => env.find? (auxName k i))

/-- Pass 3. A proof becomes a reference `Cut.aux_k_i ctx`; anything else (a piece of a statement, data) is
spliced in: the elaborated piece itself with the local variables substituted, so that the declaration is
the term the elaborator would have built from the uncut source. Either way it is checked against the goal. -/
def useAux (k i : Nat) (T : Expr) : MetaM Expr := do
  let some ci ← findPiece? k i | throwError "cut {k}: piece {auxName k i} is missing"
  let fvars ← ctxFVars
  let e ← if (← isProp T) then
      pure <| mkAppN (mkConst ci.name (ci.levelParams.map mkLevelParam)) (← argsFor ci.type fvars)
    else
      let some v := ci.value? | throwError "cut {k}: piece {ci.name} has no value"
      let mut b := v
      for _ in fvars do
        match b with
        | .lam _ _ body _ => b := body
        | .letE _ _ _ body _ => b := body
        | _ => throwError "cut {k}: piece {ci.name} does not bind the local context"
      pure (b.instantiateRev fvars)
  let ety ← inferType e
  unless (← isDefEq ety T) do
    throwError "cut {k}: the piece proves{indentExpr ety}\nbut the goal here is{indentExpr T}"
  return e

def isRecording : CoreM Bool := return cut.record.get (← getOptions)

syntax (name := cutTerm) "cut% " num : term
syntax (name := cutTac) "cut_rest " num : tactic

@[term_elab cutTerm] def elabCutTerm : TermElab := fun stx expectedType? => do
  let k := stx[1].isNatLit?.get!
  tryPostponeIfNoneOrMVar expectedType?
  let some T := expectedType? | throwError "cut% {k}: no expected type"
  let T ← instantiateMVars T
  if T.hasExprMVar then
    tryPostpone
    throwError "cut% {k}: the expected type contains metavariables{indentExpr T}"
  if (← isRecording) && (← findPiece? k 0).isNone then
    let e ← recordGoal k 0 T
    if (← getEnv).contains (goalName k 0) && !(← getEnv).contains (countName k) then addNat (countName k) 1
    return e
  else useAux k 0 T

@[tactic cutTac] def evalCutTac : Tactic := fun stx => do
  let k := stx[1].isNatLit?.get!
  let goals ← getUnsolvedGoals
  if (← isRecording) && !(← getEnv).contains (countName k) then
    let mut i := 0
    for g in goals do
      g.withContext do g.assign (← recordGoal k i (← g.getType))
      i := i + 1
    if goals.length == 0 || (← getEnv).contains (goalName k 0) then addNat (countName k) goals.length
  else
    let m ← getNat (countName k)
    unless m == goals.length do throwError "cut_rest {k}: {m} goals were recorded, {goals.length} here"
    let mut i := 0
    for g in goals do
      g.withContext do g.assign (← useAux k i (← g.getType))
      i := i + 1
  setGoals []

/-- Pass 1 driver: run a command in record mode, then keep only the `Cut.*` declarations it added. -/
elab "cut_record " "in " cmd:command : command => do
  let env0 ← getEnv
  recorded.set #[]
  withScope (fun s => { s with opts := (s.opts.set `cut.record true).set `Elab.async false }) do
    elabCommand cmd
  if (← MonadLog.hasErrors) then
    setEnv env0  -- a failed skeleton leaves nothing behind
    return
  let env1 ← getEnv
  let names := (← recorded.get).foldl (init := #[]) fun acc n => if acc.contains n then acc else acc.push n
  recorded.set #[]
  setEnv env0
  let mut n : Nat := 0
  for name in names do
    match env1.find? name with
    | some (.axiomInfo v) => liftCoreM <| addDecl (.axiomDecl { v with }); n := n + 1
    | some (.defnInfo v) => liftCoreM <| addDecl (.defnDecl { v with })
    | some (.thmInfo v) => liftCoreM <| addDecl (.thmDecl { v with })
    | _ => pure ()
  logInfo m!"cut_record: {n} goals recorded"

/-- Open the recorded goals of cut `k` as metavariables, hypotheses introduced under their original names. -/
def openGoals (k : Nat) : MetaM (Array (ConstantInfo × Expr × MVarId)) := do
  let m ← getNat (countName k)
  let mut r := #[]
  for i in [0:m] do
    let ci ← getConstInfo (goalName k i)
    let mvar ← mkFreshExprSyntheticOpaqueMVar ci.type
    let (_, g) ← mvar.mvarId!.introNP (← getNat (arityName k i))
    r := r.push (ci, mvar, g)
  return r

def closeGoals (k : Nat) (gs : Array (ConstantInfo × Expr × MVarId)) : TermElabM Unit := do
  synthesizeSyntheticMVarsNoPostponing
  let mut i := 0
  for (ci, mvar, _) in gs do
    let v ← instantiateMVars mvar
    if v.hasMVar then throwError "cut_piece {k}: the proof of goal {i} still contains metavariables"
    if v.hasSorry then throwError "cut_piece {k}: the proof of goal {i} contains sorry"
    if (← isProp ci.type) then
      addDecl <| .thmDecl { name := auxName k i, levelParams := ci.levelParams, type := ci.type, value := v }
    else
      addDecl <| .defnDecl { name := auxName k i, levelParams := ci.levelParams, type := ci.type, value := v,
                             hints := .abbrev, safety := .safe }
    recorded.modify (·.push (auxName k i))
    i := i + 1

syntax (name := cutPieceTerm) "cut_piece " num " := " term : command
syntax (name := cutPieceTac) "cut_piece " num " => " tacticSeq : command

@[command_elab cutPieceTerm] def elabCutPieceTerm : CommandElab := fun stx => do
  let k := stx[1].isNatLit?.get!
  liftTermElabM do
    let gs ← openGoals k
    unless gs.size == 1 do throwError "cut_piece {k}: {gs.size} goals recorded, a term proves exactly one"
    let (ci, _, g) := gs[0]!
    withLevelNames ci.levelParams <| g.withContext do
      let e ← elabTermEnsuringType stx[3] (← g.getType)
      synthesizeSyntheticMVarsNoPostponing
      g.assign e
    closeGoals k gs

@[command_elab cutPieceTac] def elabCutPieceTac : CommandElab := fun stx => do
  let k := stx[1].isNatLit?.get!
  liftTermElabM do
    let gs ← openGoals k
    if gs.isEmpty then return
    let us := gs.foldl (init := []) fun acc (ci, _, _) => ci.levelParams.foldl (fun a u => if a.contains u then a else a ++ [u]) acc
    withLevelNames us do
      let goals := gs.toList.map (·.2.2)
      let rest ← Tactic.run goals.head! do
        setGoals goals
        evalTactic stx[3]
      unless rest.isEmpty do
        throwError "cut_piece {k}: unsolved goals\n{goalsToMessageData rest}"
    closeGoals k gs

/-- Replace `Cut.goal_k_i` by `Cut.lnk_k_i` in every piece (pieces that were themselves cut depend on later goals). -/
partial def link (name : Name) : StateT NameSet CoreM Unit := do
  -- name = Cut.aux_k_i ; produces Cut.lnk_k_i
  let .str p s := name | return
  unless p == `Cut && s.startsWith "aux_" do return
  let tgt := Name.str p ("lnk_" ++ (s.drop 4).toString)
  if (← get).contains name || (← getEnv).contains tgt then return
  modify (·.insert name)
  let some (.thmInfo v) := (← getEnv).find? name | return
  let deps := v.value.getUsedConstants.filter fun n => match n with
    | .str `Cut s => s.startsWith "goal_"
    | _ => false
  let toAux (n : Name) : Name := match n with
    | .str p s => .str p ("aux_" ++ (s.drop 5).toString)
    | n => n
  let toLnk (n : Name) : Name := match n with
    | .str p s => .str p ("lnk_" ++ (s.drop 5).toString)
    | n => n
  for d in deps do
    unless (← getEnv).contains (toAux d) do throwError "cut_link: {name} needs {toAux d}, which is missing"
    link (toAux d)
  let value := if deps.isEmpty then v.value else v.value.replace fun e => match e with
    | .const n ls => if deps.contains n then some (.const (toLnk n) ls) else none
    | _ => none
  addDecl <| .thmDecl { v with name := tgt, value }

elab "cut_link" : command => do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc n _ => match n with
    | .str `Cut s => if s.startsWith "aux_" then acc.push n else acc
    | _ => acc
  liftCoreM <| (names.forM link).run' {}

/-- `cut_load "piece.olean"`: copy the `Cut.*` declarations of an .olean written by another process
(started from a snapshot of THIS module) into the current environment. The kernel re-checks them.
`cut_load "x.olean" k` copies only the recorded goals of cut `k` (what a piece needs). -/
elab "cut_load " path:str k?:(num)? : command => do
  let (data, _region) ← readModuleData path.getString
  let wanted (n : Name) : Bool := match k? with
    | none => (`Cut).isPrefixOf n
    | some k =>
      let k := k.getNat
      n == countName k || (match n with
        | .str `Cut s => s.startsWith s!"goal_{k}_"
        | .str (.str `Cut s) "arity" => s.startsWith s!"goal_{k}_"
        | _ => false)
  let rank (ci : ConstantInfo) : Nat := match ci with | .axiomInfo _ => 0 | .defnInfo _ => 0 | _ => 1
  for r in [0, 1] do
    for ci in data.constants do
      unless wanted ci.name && rank ci == r && !(← getEnv).contains ci.name do continue
      match ci with
      | .axiomInfo v => liftCoreM <| addDecl (.axiomDecl { v with })
      | .defnInfo v => liftCoreM <| addDecl (.defnDecl { v with })
      | .thmInfo v => liftCoreM <| addDecl (.thmDecl { v with })
      | _ => pure ()

end Cut
