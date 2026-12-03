/- UNTRUSTED. The "stepper": a proof-producing evaluator.

It takes a closed decidable statement whose usual proof is ONE long kernel computation
(`by decide +kernel`: `of_decide_eq_true (Eq.refl true)`), evaluates it itself (call by value, an
explicit stack, no recursion on the data), and writes the evaluation down as many small pieces:

  * `<decl>._step_<k> : t_a = t_b`   auxiliary theorems; the proof is a chain of at most `stepper.chunk`
                                     instances of equation lemmas, joined with `congrArg` / `congrFun` /
                                     `Eq.trans`. A kernel only TYPE-CHECKS it; there is no long reduction.
  * `<decl>._val_<k> : T := C …`     auxiliary definitions that give a name to every `stepper.valChunk`
                                     constructors of a large intermediate value, so that no statement
                                     ever contains a large or deep term.
  * a short final proof of the SAME statement.

Nothing here is trusted: every piece goes through the kernel like any other declaration, and a wrong
piece is refused. If the stepper meets something it does not understand it raises an error that says
what, the pieces made so far are dropped, and the caller keeps the original proof.

See README.md for the design, the measurements and the limits. -/
import Lean
open Lean Meta Elab

namespace Stepper

register_option stepper.enable : Bool := {
  defValue := false, descr := "send `decide +kernel` through the stepper (falls back to the stock tactic on refusal)" }
register_option stepper.chunk : Nat := {
  defValue := 1000, descr := "proof nodes per auxiliary theorem" }
register_option stepper.valChunk : Nat := {
  defValue := 256, descr := "constructors per auxiliary value definition" }
register_option stepper.memoMin : Nat := {
  defValue := 8, descr := "remember the result of a sub-evaluation that took at least this many steps" }
register_option stepper.minSteps : Nat := {
  defValue := 0, descr := "refuse (keep the original proof) when the whole evaluation takes fewer steps than this" }
register_option stepper.stats : String := {
  defValue := "", descr := "append one JSON line per stepped theorem (and one per piece) to this file" }
register_option stepper.verbose : Bool := {
  defValue := false, descr := "say what was done, or why a theorem was left untouched" }

/-! ## Rules: equation lemmas read as rewrite rules -/

/-- A theorem `∀ x₁ … xₙ, lhs = rhs` (some `xᵢ` may be hypotheses), read left to right. -/
structure Rule where
  name     : Name
  lparams  : List Name
  nvars    : Nat
  /-- binder types; loose bound variables refer to earlier binders -/
  varTys   : Array Expr
  lhs      : Expr
  rhs      : Expr
  lhsArgs  : Array Expr
  headLvls : List Level
  deriving Inhabited

def mkRule (thm : Name) : MetaM Rule := do
  let ci ← getConstInfo thm
  let mut ty := ci.type
  let mut tys := #[]
  while ty.isForall do
    tys := tys.push ty.bindingDomain!
    ty := ty.bindingBody!
  let some (_, lhs, rhs) := ty.eq? | throwError "stepper: {thm} is not an equation"
  let .const _ ls := lhs.getAppFn | throwError "stepper: the left side of {thm} is not an application of a constant"
  return { name := thm, lparams := ci.levelParams, nvars := tys.size, varTys := tys, lhs, rhs,
           lhsArgs := lhs.getAppArgs, headLvls := ls }

inductive Kind where
  /-- nothing to do: a type, an axiom, a constant this program cannot reduce -/
  | atom
  | ctor (numParams numFields : Nat)
  /-- a function with equation lemmas; `strict` lists the argument positions evaluated first
      (`none`: every argument that is data) -/
  | rules (rs : Array Rule) (arity : Nat) (strict : Option (Array Nat))
  | matcher (rs : Array Rule) (arity : Nat) (discrs : Array Nat)
  | succ
  | ite
  | dite
  | decide

def Kind.arity : Kind → Nat
  | .atom => 1000000
  | .ctor p f => p + f
  | .rules _ a _ => a
  | .matcher _ a _ => a
  | .succ => 1
  | .ite => 5
  | .dite => 5
  | .decide => 2

/-- Arithmetic on `Nat` literals is left to the kernel's big-number arithmetic (one `rfl` leaf):
`pre` leading type and instance arguments, then two numerals. -/
structure NatOp where
  pre   : Nat
  f     : Nat → Nat → Expr
  resTy : Expr

def NatOp.applies (o : NatOp) (args : Array Expr) : Bool :=
  args.size == o.pre + 2 && (o.pre == 0 || args[0]!.isConstOf ``Nat) &&
    (o.pre != 4 || (args[1]!.isConstOf ``Nat && args[2]!.isConstOf ``Nat))

structure CInfo where
  kind      : Kind
  natOp     : Option NatOp := none
  /-- a recursor (`T.rec`, `T.casesOn`, `T.brecOn`, …): never left applied inside a term, because the
      kernel's `whnf_core` would run it to the end wherever a β-step has to be seen through -/
  recLike   : Bool := false
  /-- arguments before this position are never rewritten: a later type depends on one of them -/
  prefixLen : Nat

/-- Types and universe levels for congruence under one head `P = c a₁ … a_prefixLen`. -/
structure PrefixInfo where
  nargs  : Nat
  argTy  : Array Expr
  argLvl : Array Level
  /-- `sufTy[i]` is the type of `P b₀ … b_{i-1}` (size `nargs + 1`) -/
  sufTy  : Array Expr
  sufLvl : Array Level
  /-- argument `i` is data: not a type, a proof, an instance or a function -/
  data   : Array Bool

structure ValDef where
  body : Expr
  ty   : Expr
  lvl  : Level
  size : Nat

structure MemoEntry where
  v    : Expr
  prf  : Option Expr
  size : Nat
  cost : Nat

/-- An application being evaluated. Invariant: `acc : e0 = cur` (`none`: by reflexivity or by a silent
β/ζ step), `size` counts the proof nodes of `acc`. -/
structure AFrame where
  e0     : Expr
  cur    : Expr
  acc    : Option Expr := none
  size   : Nat := 0
  ty     : Expr
  lvl    : Level
  argIdx : Nat := 0
  start  : Nat
  isProp : Bool := false
  /-- type of the argument being evaluated (set when the frame is suspended) -/
  childTy  : Expr := .sort .zero
  childLvl : Level := Level.zero

inductive Frame where
  /-- waits for the value of argument `argIdx` of `f.cur` -/
  | app (f : AFrame)
  /-- wait for the truth of the condition of `f.cur` -/
  | ite (f : AFrame)
  | dite (f : AFrame)
  | decide (f : AFrame)
  | not (a : Expr)
  | andL (a b : Expr)
  | andR (a b ha : Expr)
  | orL (a b : Expr)
  | orR (a b hna : Expr)

inductive Ctrl where
  | eval (e ty : Expr) (lvl : Level)
  | cont (f : AFrame)
  /-- the term under evaluation equals the value `v`; `prf = none`: by a silent step -/
  | ret (v : Expr) (prf : Option Expr) (size : Nat)
  | evalProp (c : Expr)
  /-- `prf : c` if `truth`, else `prf : ¬ c` -/
  | retProp (truth : Bool) (prf : Expr) (size : Nat)

structure Piece where
  name : Name
  kind : String
  size : Nat
  ms   : Float

structure Cfg where
  declName : Name
  chunk    : Nat
  valChunk : Nat

structure St where
  infos    : Std.HashMap Name CInfo := {}
  prefixes : Std.HashMap Expr PrefixInfo := {}
  vals     : Std.HashMap Name ValDef := {}
  /-- terms known to be values ↦ number of explicit constructors (0: not counted yet) -/
  valSize  : Std.HashMap Expr Nat := {}
  memo     : Std.HashMap Expr MemoEntry := {}
  memoMin  : Nat := 8
  stack    : Array Frame := #[]
  maxStack : Nat := 0
  /-- rule applications actually made -/
  steps    : Nat := 0
  /-- steps saved by reusing a remembered result (counted so that a frame's cost includes them) -/
  credit   : Nat := 0
  nextThm  : Nat := 0
  nextVal  : Nat := 0
  nextRule : Nat := 0
  pieces   : Array Piece := #[]
  memoHits : Nat := 0

abbrev M := ReaderT Cfg (StateRefT St MetaM)

def refuse {α} (msg : MessageData) : M α := throwError "stepper: {msg}"

def short (e : Expr) : M String := do
  let s := toString (← ppExpr e)
  return if s.length > 240 then String.ofList (s.toList.take 240) ++ " …" else s

def push (fr : Frame) : M Unit :=
  modify fun s =>
    let stack := s.stack.push fr
    { s with maxStack := max s.maxStack stack.size, stack }

def pop : M (Option Frame) :=
  modifyGet fun s => (s.stack.back?, { s with stack := s.stack.pop })

/-! ## Small term builders -/

def mkEqC (lvl : Level) (ty a b : Expr) : Expr := mkApp3 (mkConst ``Eq [lvl]) ty a b
def mkReflC (lvl : Level) (ty a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [lvl]) ty a
def mkTransC (lvl : Level) (ty a b c h₁ h₂ : Expr) : Expr := mkApp6 (mkConst ``Eq.trans [lvl]) ty a b c h₁ h₂
/-- `lhs = rhs` by a kernel computation that is known to be short (literal arithmetic, one δ step). -/
def mkLeaf (lvl : Level) (ty lhs rhs : Expr) : Expr :=
  mkApp2 (mkConst ``id [Level.zero]) (mkEqC lvl ty lhs rhs) (mkReflC lvl ty rhs)

def boolE (b : Bool) : Expr := if b then mkConst ``Bool.true else mkConst ``Bool.false
def natE : Expr := mkConst ``Nat
def boolTy : Expr := mkConst ``Bool
def propE : Expr := mkSort Level.zero

def natLit? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | .const ``Nat.zero _ => some 0
  | .app (.app (.app (.const ``OfNat.ofNat _) (.const ``Nat _)) (.lit (.natVal n))) _ => some n
  | _ => none

def AFrame.extend (fr : AFrame) (cur' h : Expr) (hsize : Nat) : AFrame :=
  match fr.acc with
  | none => { fr with cur := cur', acc := some h, size := hsize }
  | some p => { fr with cur := cur', acc := some (mkTransC fr.lvl fr.ty fr.e0 fr.cur cur' p h),
                        size := fr.size + hsize + 1 }

/-! ## What is known about a constant -/

def prefixLenOf (ty : Expr) : Nat := Id.run do
  let mut t := ty
  let mut i := 0
  let mut p := 0
  while t.isForall do
    if t.bindingBody!.hasLooseBVar 0 then p := i + 1
    t := t.bindingBody!
    i := i + 1
  return p

def natOp? (c : Name) : Option NatOp :=
  let nat (pre : Nat) (f : Nat → Nat → Nat) : Option NatOp := some ⟨pre, fun a b => mkRawNatLit (f a b), natE⟩
  let bool (pre : Nat) (f : Nat → Nat → Bool) : Option NatOp := some ⟨pre, fun a b => boolE (f a b), boolTy⟩
  match c with
  | ``Nat.add => nat 0 (· + ·) | ``Nat.sub => nat 0 (· - ·) | ``Nat.mul => nat 0 (· * ·)
  | ``Nat.div => nat 0 (· / ·) | ``Nat.mod => nat 0 (· % ·) | ``Nat.gcd => nat 0 Nat.gcd
  | ``Nat.pow => nat 0 (· ^ ·) | ``Nat.land => nat 0 Nat.land | ``Nat.lor => nat 0 Nat.lor
  | ``Nat.xor => nat 0 Nat.xor | ``Nat.shiftLeft => nat 0 (· <<< ·) | ``Nat.shiftRight => nat 0 (· >>> ·)
  | ``Nat.beq => bool 0 (· == ·) | ``Nat.ble => bool 0 (fun a b => decide (a ≤ b))
  | ``HAdd.hAdd => nat 4 (· + ·) | ``HSub.hSub => nat 4 (· - ·) | ``HMul.hMul => nat 4 (· * ·)
  | ``HDiv.hDiv => nat 4 (· / ·) | ``HMod.hMod => nat 4 (· % ·) | ``HPow.hPow => nat 4 (· ^ ·)
  | ``Add.add => nat 2 (· + ·) | ``Sub.sub => nat 2 (· - ·) | ``Mul.mul => nat 2 (· * ·)
  | ``Div.div => nat 2 (· / ·) | ``Mod.mod => nat 2 (· % ·)
  | ``Max.max => nat 2 max | ``Min.min => nat 2 min
  | ``BEq.beq => bool 2 (· == ·)
  | _ => none

def nextName (pfx : String) (k : Nat) : M Name := do
  return Name.str (← read).declName s!"{pfx}{k}"

def addPiece (decl : Declaration) (name : Name) (kind : String) (size : Nat) : M Unit := do
  let t0 ← IO.monoNanosNow
  withOptions (Elab.async.set · false) <| addDecl decl
  let t1 ← IO.monoNanosNow
  modify fun s => { s with pieces := s.pieces.push { name, kind, size, ms := (t1 - t0).toFloat / 1e6 } }

/-- `∀ params fields, proj (mk fields) = fieldᵢ`, by `rfl` (cheap: the kernel stops at the free
variables). Projections have no equation lemmas of their own, so one is made here. -/
def mkProjRule (c : Name) (pinfo : ProjectionFunctionInfo) : M Rule := do
  let cinfo ← getConstInfoCtor pinfo.ctorName
  let lvls := cinfo.levelParams.map mkLevelParam
  let (type, value) ← forallTelescope cinfo.type fun xs _ => do
    let ps := xs.extract 0 pinfo.numParams
    let lhs := mkApp (mkAppN (mkConst c lvls) ps) (mkAppN (mkConst pinfo.ctorName lvls) xs)
    let eq ← mkEq lhs xs[pinfo.numParams + pinfo.i]!
    return (← mkForallFVars xs eq, ← mkLambdaFVars xs (← mkEqRefl lhs))
  let k ← modifyGet fun s => (s.nextRule, { s with nextRule := s.nextRule + 1 })
  let name ← nextName "_rule_" k
  addPiece (.thmDecl { name, levelParams := cinfo.levelParams, type, value }) name "rule" 1
  mkRule name

def mkInfo (c : Name) : M CInfo := do
  let env ← getEnv
  let some ci := env.find? c | return { kind := .atom, prefixLen := 0 }
  let p := prefixLenOf ci.type
  let recLike := (match ci with | .recInfo _ => true | _ => false) || isAuxRecursor env c
  let mk (k : Kind) : CInfo := { kind := k, prefixLen := p, natOp := natOp? c, recLike }
  let fromThms (thms : Array Name) (strict : Option (Array Nat)) : M CInfo := do
    let rs ← thms.mapM (mkRule ·)
    if rs.isEmpty then return mk .atom
    return mk (.rules rs rs[0]!.lhsArgs.size strict)
  if c == ``ite then return mk .ite
  if c == ``dite then return mk .dite
  if c == ``Decidable.decide then return mk .decide
  if c == ``Nat.succ then return mk .succ
  -- lazy in everything but the Boolean that is inspected
  if c == ``and then return ← fromThms #[``Bool.true_and, ``Bool.false_and] (some #[0])
  if c == ``or then return ← fromThms #[``Bool.true_or, ``Bool.false_or] (some #[0])
  if c == ``not then return ← fromThms #[``Bool.not_true, ``Bool.not_false] (some #[0])
  match ci with
  | .ctorInfo v => return mk (.ctor v.numParams v.numFields)
  | .defnInfo _ =>
    if let some mi ← getMatcherInfo? c then
      try
        let eqns ← Match.getEquationsFor c
        let rs ← eqns.eqnNames.mapM (mkRule ·)
        let first := mi.getFirstDiscrPos
        return mk (.matcher rs mi.arity ((Array.range mi.numDiscrs).map (· + first)))
      catch _ => return mk .atom
    if let some pinfo ← getProjectionFnInfo? c then
      -- a structure projection (a class method too): the structure is evaluated, then projected
      try
        let r ← mkProjRule c pinfo
        return mk (.rules #[r] (pinfo.numParams + 1) (some #[pinfo.numParams]))
      catch _ => return mk .atom
    if isAuxRecursor env c || isNoConfusion env c then
      return mk .atom
    try
      match ← getEqnsFor? c with
      | some eqs => fromThms eqs (if c == ``cond then some #[1] else none)
      | none =>
        match ← getUnfoldEqnFor? c (nonRec := true) with
        | some eq => fromThms #[eq] none
        | none => return mk .atom
    catch _ => return mk .atom
  | _ => return mk .atom

def getInfo (c : Name) : M CInfo := do
  if let some i := (← get).infos[c]? then return i
  let i ← mkInfo c
  modify fun s => { s with infos := s.infos.insert c i }
  return i

def isDataTy (d : Expr) (bi : BinderInfo) : MetaM Bool := do
  if bi.isInstImplicit then return false
  let d' ← whnfD d
  if d'.isSort || d'.isForall then return false
  if ← isProp d then return false
  if (← isClass? d).isSome then return false
  return true

def mkPrefixInfo (pfx : Expr) : MetaM PrefixInfo := do
  let mut ty := (← inferType pfx).headBeta
  let mut argTy := #[]
  let mut argLvl := #[]
  let mut sufTy := #[]
  let mut sufLvl := #[]
  let mut data := #[]
  for _ in [0:64] do
    let ty' ← if ty.isForall then pure ty else whnfD ty
    let .forallE _ d b bi := ty' | break
    if b.hasLooseBVars then break
    argTy := argTy.push d
    argLvl := argLvl.push (← getLevel d)
    sufTy := sufTy.push ty'
    sufLvl := sufLvl.push (← getLevel ty')
    data := data.push (← isDataTy d bi)
    ty := b.headBeta
  sufTy := sufTy.push ty
  sufLvl := sufLvl.push (← getLevel ty)
  return { nargs := argTy.size, argTy, argLvl, sufTy, sufLvl, data }

def getPI (f : Expr) (args : Array Expr) (p : Nat) : M PrefixInfo := do
  let pfx := if p == 0 then f else mkAppN f (args.extract 0 p)
  if let some pi := (← get).prefixes[pfx]? then return pi
  let pi ← mkPrefixInfo pfx
  modify fun s =>
    let prefixes := if s.prefixes.size > 20000 then {} else s.prefixes
    { s with prefixes := prefixes.insert pfx pi }
  return pi

/-! ## Values -/

def markValue (e : Expr) (size : Nat := 0) : M Unit := do
  if e.isApp then
    modify fun s =>
      let valSize := if s.valSize.size > 400000 then {} else s.valSize
      { s with valSize := valSize.insert e size }

/-- Is `e` known to be a value: a literal, a function, a type, a named value, or a constructor
application that `finishValue` has registered? Constant time: values are never walked. -/
partial def isValue (e : Expr) : M Bool := do
  match e with
  | .lit _ | .lam .. | .sort _ | .forallE .. => return true
  | .mdata _ e => isValue e
  | .const n _ =>
    if (← get).vals.contains n then return true
    return (← getInfo n).kind.arity > 0
  | .app .. =>
    if (natLit? e).isSome then return true
    if (← get).valSize.contains e then return true
    let f := e.getAppFn
    let .const c _ := f | return false
    let info ← getInfo c
    if let some o := info.natOp then
      if o.applies e.getAppArgs then return false
    match info.kind with
    | .atom => return !info.recLike
    | .succ => return false
    | .ctor np nf =>
      -- a saturated constructor application counts as a value once `finishValue` has seen it
      -- (and counted it, and perhaps named it); until then it is evaluated like anything else
      return e.getAppNumArgs < np + nf
    | k => return e.getAppNumArgs < k.arity
  | _ => return false

/-- Number of explicit constructors of a value, counted up to `cap`. -/
partial def explicitSize (e : Expr) (cap : Nat) : M Nat := do
  if !e.isApp || (natLit? e).isSome then return 1
  if let some n := (← get).valSize[e]? then
    if n > 0 then return n
  let mut n := 1
  for a in e.getAppArgs do
    if n > cap then break
    if a.isApp then n := n + (← explicitSize a (cap - n))
  return n

/-- Turn the proof so far into `<decl>._step_<k> : e0 = cur`. -/
def flush (fr : AFrame) : M AFrame := do
  let some p := fr.acc | return fr
  if fr.size ≤ 1 then return fr
  let k ← modifyGet fun s => (s.nextThm, { s with nextThm := s.nextThm + 1 })
  let name ← nextName "_step_" k
  addPiece (.thmDecl { name, levelParams := [], type := mkEqC fr.lvl fr.ty fr.e0 fr.cur, value := p })
    name "step" fr.size
  return { fr with acc := some (mkConst name), size := 1 }

/-- Give the value `v` a name: `<decl>._val_<k> : ty := v`. -/
def nameValue (v ty : Expr) (lvl : Level) (size : Nat) : M Expr := do
  let k ← modifyGet fun s => (s.nextVal, { s with nextVal := s.nextVal + 1 })
  let name ← nextName "_val_" k
  addPiece (.defnDecl { name, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe })
    name "val" size
  modify fun s => { s with vals := s.vals.insert name { body := v, ty, lvl, size } }
  return mkConst name

/-! ## Congruence -/

/-- `e = f a₀ … aₙ`, `h : aᵢ = new`. Returns `e' = f a₀ … new … aₙ` and a proof of `e = e'`. -/
def congrArgAt (e : Expr) (i : Nat) (new h : Expr) (resTy? : Option (Expr × Level)) : M (Expr × Expr) := do
  let f := e.getAppFn
  let args := e.getAppArgs
  let old := args[i]!
  let .const c _ := f | refuse "congruence under a head that is not a constant"
  let p := (← getInfo c).prefixLen
  if i ≥ p then
    let pi ← getPI f args p
    if args.size - p ≤ pi.nargs then
      let j := i - p
      let fn := mkAppN f (args.extract 0 i)
      let mut prf := mkApp6 (mkConst ``congrArg [pi.argLvl[j]!, pi.sufLvl[j+1]!])
        pi.argTy[j]! pi.sufTy[j+1]! old new fn h
      let mut lhs := mkApp fn old
      let mut rhs := mkApp fn new
      for k in [i+1:args.size] do
        let jk := k - p
        prf := mkApp6 (mkConst ``congrFun [pi.argLvl[jk]!, pi.sufLvl[jk+1]!])
          pi.argTy[jk]! (mkLambda `x .default pi.argTy[jk]! pi.sufTy[jk+1]!) lhs rhs prf args[k]!
        lhs := mkApp lhs args[k]!
        rhs := mkApp rhs args[k]!
      return (rhs, prf)
  -- The position is one a later type mentions (a discriminant of a `match`): congruence through
  -- `fun x => f … x …`, which type-checks only when the result type does not really depend on `x`.
  let some (resTy, resLvl) := resTy? | refuse m!"cannot rewrite argument {i} of {c}: a type depends on it"
  let argTy ← inferType old
  let argLvl ← getLevel argTy
  let ctx := mkLambda `x .default argTy (mkAppN f (args.set! i (.bvar 0)))
  let prf := mkApp6 (mkConst ``congrArg [argLvl, resLvl]) argTy resTy old new ctx h
  return (mkAppN f (args.set! i new), prf)

/-- Replace the named value at `path` (argument positions from the root of `e`) by its definition. -/
partial def exposeAt (e : Expr) (path : List Nat) (resTy? : Option (Expr × Level)) : M (Expr × Expr) := do
  match path with
  | [] =>
    let .const n _ := e | refuse "internal error: nothing to unfold"
    let some vd := (← get).vals[n]? | refuse "internal error: nothing to unfold"
    markValue vd.body vd.size
    return (vd.body, mkLeaf vd.lvl vd.ty e vd.body)
  | i :: rest =>
    let (sub, h) ← exposeAt e.getAppArgs[i]! rest none
    congrArgAt e i sub h resTy?

/-! ## Matching a rule -/

inductive MatchRes where
  | ok
  | fail
  | expose (path : List Nat)
  | stuck (why : String)

partial def matchPat (nvars : Nat) (pat t : Expr) (path : List Nat) (inVal : Bool) :
    StateT (Array (Option Expr)) M MatchRes := do
  match pat with
  | .bvar i =>
    let k := nvars - 1 - i
    match (← get)[k]! with
    | none =>
      modify (·.set! k (some t))
      if inVal then markValue t
      return .ok
    | some t' =>
      if t' == t then return .ok
      match natLit? t', natLit? t with
      | some a, some b => return if a == b then .ok else .fail
      | _, _ => return .fail
  | .mdata _ p => matchPat nvars p t path inVal
  | _ =>
    let t := t.consumeMData
    if !pat.hasLooseBVars then
      if pat == t then return .ok
      if let some n := natLit? pat then
        match natLit? t with
        | some m => return if n == m then .ok else .fail
        | none => return .stuck s!"a numeral was expected"
    let .const pc _ := pat.getAppFn | return .stuck s!"unsupported pattern"
    let pargs := pat.getAppArgs
    if pc == ``Nat.succ && pargs.size == 1 then
      match natLit? t with
      | some 0 => return .fail
      | some (m+1) => return ← matchPat nvars pargs[0]! (mkRawNatLit m) path inVal
      | none => return .stuck "a numeral was expected"
    if pc == ``HAdd.hAdd && pargs.size == 6 then
      if let some k := natLit? pargs[5]! then
        match natLit? t with
        | some m => if m < k then return .fail else return ← matchPat nvars pargs[4]! (mkRawNatLit (m - k)) path inVal
        | none => return .stuck "a numeral was expected"
    let pIsCtor := match (← getInfo pc).kind with | .ctor .. => true | _ => false
    if let .const tn _ := t then
      if pIsCtor && (← getThe St).vals.contains tn then return .expose path.reverse
    let .const tc _ := t.getAppFn | return .stuck "an argument is not a value"
    let targs := t.getAppArgs
    if tc == pc then
      if targs.size != pargs.size then return .stuck "arity mismatch in a pattern"
      let inVal ← if inVal then pure true else if pIsCtor then isValue t else pure false
      for i in [0:pargs.size] do
        match ← matchPat nvars pargs[i]! targs[i]! (i :: path) inVal with
        | .ok => continue
        | r => return r
      return .ok
    else if pIsCtor then
      match (← getInfo tc).kind with
      | .ctor .. => return .fail
      | _ => return .stuck "an argument is not a value"
    else
      return .fail

/-! ## Deciding a proposition whose arguments are values -/

def leafDecide (c inst : Expr) (truth : Bool) : Expr :=
  if truth then mkApp3 (mkConst ``of_decide_eq_true) c inst (mkReflC Level.one boolTy (boolE true))
  else mkApp3 (mkConst ``of_decide_eq_false) c inst (mkReflC Level.one boolTy (boolE false))

/-- Unfold the named values of `e` completely, giving up after `fuel` nodes. -/
partial def expandVal (e : Expr) : StateT Nat (OptionT M) Expr := do
  let fuel ← get
  if fuel == 0 then failure
  set (fuel - 1)
  match e with
  | .const n _ =>
    match (← getThe St).vals[n]? with
    | some vd => expandVal vd.body
    | none => return e
  | .app .. =>
    if (natLit? e).isSome then return e
    let args ← e.getAppArgs.mapM expandVal
    return mkAppN e.getAppFn args
  | _ => return e

/-- A cheap sub-computation left to the kernel: the instance is found by the elaborator, Lean's own
evaluator (untrusted, under a heartbeat budget) says which way it goes, and the kernel redoes it. -/
def genericDecide (c : Expr) : M (Bool × Expr) := do
  let inst ← try synthInstance (mkApp (mkConst ``Decidable) c)
    catch _ => refuse m!"no `Decidable` instance for {← short c}"
  let d := mkApp2 (mkConst ``Decidable.decide) c inst
  -- also catches "maximum recursion depth" and the heartbeat limit: both mean "not cheap"
  let r ← tryCatchRuntimeEx
      (do let hb ← IO.getNumHeartbeats
          withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 20000 * 1000, initHeartbeats := hb }) do
            withAtLeastTransparency .default <| whnf d)
      (fun _ => do refuse m!"a leaf proposition is too expensive to leave to the kernel: {← short c}")
  if r.isConstOf ``Bool.true then return (true, leafDecide c inst true)
  if r.isConstOf ``Bool.false then return (false, leafDecide c inst false)
  refuse m!"cannot decide {← short c}"

/-- `c = R v₁ … vₙ` with values as arguments: its truth and a proof of `c` or of `¬ c`. -/
def decideAtom (c : Expr) : M (Bool × Expr) := do
  let natRel (a b : Expr) (inst : Expr) (f : Nat → Nat → Bool) : M (Bool × Expr) := do
    match natLit? a, natLit? b with
    | some x, some y => return (f x y, leafDecide c inst (f x y))
    | _, _ => genericDecide c
  match_expr c with
  | Eq α a b =>
    let lvl := c.getAppFn.constLevels!.head!
    match natLit? a, natLit? b with
    | some x, some y =>
      if x == y then return (true, mkReflC lvl α a)
      else return (false, mkApp3 (mkConst ``Nat.ne_of_beq_eq_false) a b (mkReflC Level.one boolTy (boolE false)))
    | _, _ =>
      if a == b then return (true, mkReflC lvl α a)
      if α.isConstOf ``Bool && a.isConst && b.isConst then
        return (false, leafDecide c (mkApp2 (mkConst ``instDecidableEqBool) a b) false)
      -- the same value under different names?
      -- (a small budget: `expandVal` recurses on the value, and a kernel `rfl` between two large
      -- values would recurse as deeply; comparing large values piecewise is not done yet)
      let ea ← (expandVal a |>.run' 2000).run
      let eb ← (expandVal b |>.run' 2000).run
      match ea, eb with
      | some ea, some eb =>
        if ea == eb then return (true, mkReflC lvl α a)
        genericDecide c
      | _, _ => refuse "two large values under different names would have to be compared"
  | LE.le α _ a b => if α.isConstOf ``Nat then natRel a b (mkApp2 (mkConst ``Nat.decLe) a b) (fun x y => decide (x ≤ y)) else genericDecide c
  | LT.lt α _ a b => if α.isConstOf ``Nat then natRel a b (mkApp2 (mkConst ``Nat.decLt) a b) (fun x y => decide (x < y)) else genericDecide c
  | GE.ge α _ a b => if α.isConstOf ``Nat then natRel a b (mkApp2 (mkConst ``Nat.decLe) b a) (fun x y => decide (x ≥ y)) else genericDecide c
  | GT.gt α _ a b => if α.isConstOf ``Nat then natRel a b (mkApp2 (mkConst ``Nat.decLt) b a) (fun x y => decide (x > y)) else genericDecide c
  | _ => genericDecide c

/-- A side condition of an equation lemma (`x = 0 → False`, from overlapping patterns). -/
def proveHyp (hyp : Expr) : M (Option Expr) := do
  match hyp with
  | .forallE _ d b _ =>
    if b.isConstOf ``False && d.isAppOfArity ``Eq 3 then
      let (truth, h) ← decideAtom d
      return if truth then none else some h
    return none
  | _ => return none

inductive RuleRes where
  | ok (inst rhs : Expr)
  | fail
  | expose (path : List Nat)
  | stuck (why : String)

def tryRule (r : Rule) (ls : List Level) (args : Array Expr) : M RuleRes := do
  let mut assign : Array (Option Expr) := Array.replicate r.nvars none
  for i in [0:r.lhsArgs.size] do
    let (res, a) ← (matchPat r.nvars r.lhsArgs[i]! args[i]! [i] false).run assign
    assign := a
    match res with
    | .ok => pure ()
    | .fail => return .fail
    | .expose p => return .expose p
    | .stuck w => return .stuck w
  -- universe parameters of the lemma, read off the head constant
  let mut lvls : List Level := []
  if !r.lparams.isEmpty then
    let pairs := r.headLvls.zip ls
    for n in r.lparams do
      match pairs.find? (fun (pl, _) => pl == .param n) with
      | some (_, l) => lvls := lvls ++ [l]
      | none => return .stuck s!"universe parameter {n} of {r.name} is not determined"
  let inst (e : Expr) : Expr := if r.lparams.isEmpty then e else e.instantiateLevelParams r.lparams lvls
  -- side conditions
  let mut vals : Array Expr := #[]
  for k in [0:r.nvars] do
    match assign[k]! with
    | some v => vals := vals.push v
    | none =>
      let hyp := (inst r.varTys[k]!).instantiateRev vals
      match ← proveHyp hyp with
      | some h => vals := vals.push h
      | none => return .fail
  return .ok (mkAppN (mkConst r.name lvls) vals) ((inst r.rhs).instantiateRev vals)

/-! ## The machine -/

/-- β and ζ at the head, silently: the kernel sees through them when it compares the two terms. -/
partial def normHead (e : Expr) : Expr :=
  match e with
  | .mdata _ e => normHead e
  | .letE _ _ v b _ => normHead (b.instantiate1 v)
  | .app .. =>
    let f := e.getAppFn
    if f.isLambda then normHead e.headBeta
    else if f.isLet || f.isMData then normHead (mkAppN (normHead f) e.getAppArgs)
    else e
  | _ => e

/-- The frame's term is a value: hand it to whoever waits for it. -/
def returnFrame (fr : AFrame) : M Ctrl := do
  let cfg ← read
  let mut fr := fr
  if fr.size > cfg.chunk then fr ← flush fr
  let cost := (← get).steps + (← get).credit - fr.start
  if cost ≥ (← get).memoMin then
    let entry : MemoEntry := { v := fr.cur, prf := fr.acc, size := fr.size, cost }
    let e0 := fr.e0
    modify fun s => { s with memo := s.memo.insert e0 entry }
    if (← get).memo.size > 100000 then
      -- keep the expensive half
      modify fun s =>
        let m := s.memoMin * 4
        { s with memoMin := m, memo := s.memo.filter fun _ e => e.cost ≥ m }
  return .ret fr.cur fr.acc fr.size

/-- A constructor applied to values: a value; a big one gets a name. -/
def finishValue (fr : AFrame) (args : Array Expr) (np : Nat) : M Ctrl := do
  let cap := (← read).valChunk
  let mut n := 1
  for i in [np:args.size] do
    if n > cap then break
    n := n + (← explicitSize args[i]! (cap - n)) - (if args[i]!.isApp then 0 else 1)
  if n > cap then
    let c ← nameValue fr.cur fr.ty fr.lvl n
    returnFrame (fr.extend c (mkLeaf fr.lvl fr.ty fr.cur c) 1)
  else
    markValue fr.cur n
    returnFrame fr

def afterStep (fr : AFrame) : M Ctrl := do
  modify fun s => { s with steps := s.steps + 1 }
  if fr.size > (← read).chunk then return .cont (← flush fr)
  return .cont fr

def doEval (e ty : Expr) (lvl : Level) : M Ctrl := do
  let e := normHead e
  if ← isValue e then return .ret e none 0
  if let some m := (← get).memo[e]? then
    modify fun s => { s with credit := s.credit + m.cost, memoHits := s.memoHits + 1 }
    -- a result used twice becomes a theorem, so that its proof is written (and checked) once
    if m.size > 4 then
      let fr ← flush { e0 := e, cur := m.v, acc := m.prf, size := m.size, ty, lvl, start := 0 }
      modify fun s => { s with memo := s.memo.insert e { m with prf := fr.acc, size := fr.size } }
      return .ret m.v fr.acc fr.size
    return .ret m.v m.prf m.size
  return .cont { e0 := e, cur := e, ty, lvl, start := (← get).steps + (← get).credit }

/-- Truth of the atom `fr.cur` (its arguments are values), carried back to `fr.e0`. -/
def finishAtom (fr : AFrame) : M Ctrl := do
  let (truth, h) ← decideAtom fr.cur
  match fr.acc with
  | none => return .retProp truth h 1
  | some hc =>
    if truth then
      return .retProp true (mkApp4 (mkConst ``Eq.mpr [Level.zero]) fr.e0 fr.cur hc h) (fr.size + 2)
    else
      let hn := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) propE propE fr.e0 fr.cur (mkConst ``Not) hc
      return .retProp false
        (mkApp4 (mkConst ``Eq.mpr [Level.zero]) (mkNot fr.e0) (mkNot fr.cur) hn h) (fr.size + 3)

def doCont (fr : AFrame) : M Ctrl := do
  let cur := normHead fr.cur
  let fr := { fr with cur }
  let f := cur.getAppFn
  let args := cur.getAppArgs
  let .const c ls := f |
    if fr.isProp then return ← finishAtom fr
    if ← isValue cur then return ← returnFrame fr
    refuse m!"cannot evaluate {← short cur}"
  let info ← getInfo c
  let p := info.prefixLen
  -- a saturated constructor application goes on to `finishValue`, which counts it and may name it
  let isCtorApp := match info.kind with | .ctor np nf => args.size == np + nf | _ => false
  if !fr.isProp && !isCtorApp then
    if ← isValue cur then return ← returnFrame fr
  -- 1. the arguments that must be values first
  let suspend (i : Nat) (ty? : Option (Expr × Level)) : M Ctrl := do
    let (ty, lvl) ← match ty? with
      | some x => pure x
      | none => do let t ← inferType args[i]!; pure (t, ← getLevel t)
    push (.app { fr with argIdx := i, childTy := ty, childLvl := lvl })
    return .eval args[i]! ty lvl
  let natOp? := if fr.isProp then none else info.natOp.filter (·.applies args)
  let explicit : Option (Array Nat) :=
    if fr.isProp then none else
    if let some o := natOp? then some #[o.pre, o.pre + 1] else
    match info.kind with
    | .rules _ _ (some s) => some s
    | .matcher _ _ d => some d
    | .succ => some #[0]
    | .ite | .dite | .decide => some #[]
    | _ => none
  match explicit with
  | some pos =>
    for i in pos do
      if i ≥ fr.argIdx && i < args.size then
        unless ← isValue args[i]! do
          return ← suspend i none
  | none =>
    if args.size > p then
      let pi ← getPI f args p
      for j in [0:pi.nargs] do
        let i := p + j
        if i ≥ fr.argIdx && i < args.size && pi.data[j]! then
          unless ← isValue args[i]! do
            return ← suspend i (some (pi.argTy[j]!, pi.argLvl[j]!))
  -- 2. one step
  if fr.isProp then return ← finishAtom fr
  if let some o := natOp? then
    match natLit? args[o.pre]!, natLit? args[o.pre+1]! with
    | some a, some b =>
      let r := o.f a b
      modify fun s => { s with steps := s.steps + 1 }
      return ← returnFrame (fr.extend r (mkLeaf Level.one o.resTy cur r) 1)
    | _, _ => refuse m!"cannot evaluate {← short cur}"
  let applyRules (rs : Array Rule) (arity : Nat) : M Ctrl := do
    for r in rs do
      match ← tryRule r ls args with
      | .ok inst rhs =>
        if args.size > arity then
          -- more arguments than the equation takes (a projection that returns a function):
          -- carry the step over the rest with `congrFun`; types are inferred, so this path is slower
          let mut h := inst
          let mut rhs := rhs
          for a in args.extract arity args.size do
            h ← mkCongrFun h a
            rhs := mkApp rhs a
          return ← afterStep ({ fr.extend rhs h 1 with argIdx := 0 })
        return ← afterStep ({ fr.extend rhs inst 1 with argIdx := 0 })
      | .fail => continue
      | .expose path =>
        let (cur', h) ← exposeAt cur path (some (fr.ty, fr.lvl))
        return .cont (fr.extend cur' h 1)
      | .stuck why => refuse m!"cannot use {r.name} on {← short cur}: {why}"
    refuse m!"no equation of {c} applies to {← short cur}"
  match info.kind with
  | .atom =>
    if info.recLike then refuse m!"a recursor is applied directly (not supported): {← short cur}"
    refuse m!"cannot evaluate {← short cur}"
  | .ctor np _ => finishValue fr args np
  | .rules rs arity _ => applyRules rs arity
  | .matcher rs arity _ => applyRules rs arity
  | .succ =>
    match natLit? args[0]! with
    | some n =>
      let r := mkRawNatLit (n + 1)
      returnFrame (fr.extend r (mkLeaf Level.one natE cur r) 1)
    | none => refuse m!"cannot evaluate {← short cur}"
  | .ite | .dite =>
    if args.size != 5 then refuse m!"cannot evaluate {← short cur}"
    push (match info.kind with | .ite => .ite fr | _ => .dite fr)
    return .evalProp args[1]!
  | .decide =>
    if args.size != 2 then refuse m!"cannot evaluate {← short cur}"
    push (.decide fr)
    return .evalProp args[0]!

/-- The value `v` of argument `fr.argIdx` has arrived. -/
def resume (fr : AFrame) (v : Expr) (prf : Option Expr) (size : Nat) : M Ctrl := do
  let i := fr.argIdx
  match prf with
  | none =>
    let args := fr.cur.getAppArgs
    return .cont { fr with cur := mkAppN fr.cur.getAppFn (args.set! i v), argIdx := i + 1 }
  | some h =>
    -- two proofs that together exceed a chunk: the larger one becomes a theorem first,
    -- so that no piece is much larger than one chunk
    let mut fr := fr
    let mut h := h
    let mut size := size
    if fr.size + size > (← read).chunk then
      if size ≥ fr.size then
        let cf ← flush { e0 := fr.cur.getAppArgs[i]!, cur := v, acc := some h, size, ty := fr.childTy, lvl := fr.childLvl, start := 0 }
        h := cf.acc.getD h
        size := cf.size
      else
        fr ← flush fr
    let (cur', hc) ← congrArgAt fr.cur i v h (some (fr.ty, fr.lvl))
    fr := { fr.extend cur' hc (size + 1) with argIdx := i + 1 }
    if fr.size > (← read).chunk then return .cont (← flush fr)
    return .cont fr

def doEvalProp (c : Expr) : M Ctrl := do
  let c := normHead c
  match_expr c with
  | And a b => push (.andL a b); return .evalProp a
  | Or a b => push (.orL a b); return .evalProp a
  | Not a => push (.not a); return .evalProp a
  | True => return .retProp true (mkConst ``True.intro) 1
  | False => return .retProp false (mkConst ``not_false) 1
  | Ne α a b =>
    let eq := mkApp3 (mkConst ``Eq c.getAppFn.constLevels!) α a b
    push (.not eq)
    return .evalProp eq
  | _ =>
    return .cont { e0 := c, cur := c, ty := propE, lvl := Level.one, start := (← get).steps + (← get).credit, isProp := true }

/-- The truth of a proposition has arrived at the frame that waits for it. -/
def resumeProp (fr : Frame) (t : Bool) (h : Expr) (size : Nat) : M Ctrl := do
  match fr with
  | .not a =>
    return if t then .retProp false (mkApp2 (mkConst ``not_not_intro) a h) (size + 1) else .retProp true h size
  | .andL a b =>
    if t then
      push (.andR a b h)
      return .evalProp b
    else
      let ab := mkAnd a b
      return .retProp false (mkLambda `h .default ab (mkApp h (mkApp3 (mkConst ``And.left) a b (.bvar 0)))) (size + 1)
  | .andR a b ha =>
    if t then return .retProp true (mkApp4 (mkConst ``And.intro) a b ha h) (size + 1)
    else
      let ab := mkAnd a b
      return .retProp false (mkLambda `h .default ab (mkApp h (mkApp3 (mkConst ``And.right) a b (.bvar 0)))) (size + 1)
  | .orL a b =>
    if t then return .retProp true (mkApp3 (mkConst ``Or.inl) a b h) (size + 1)
    else
      push (.orR a b h)
      return .evalProp b
  | .orR a b hna =>
    if t then return .retProp true (mkApp3 (mkConst ``Or.inr) a b h) (size + 1)
    else return .retProp false (mkApp4 (mkConst ``not_or_intro) a b hna h) (size + 1)
  | .ite fr =>
    let args := fr.cur.getAppArgs
    let ls := fr.cur.getAppFn.constLevels!
    let step := mkAppN (mkConst (if t then ``if_pos else ``if_neg) ls) #[args[1]!, args[2]!, h, args[0]!, args[3]!, args[4]!]
    afterStep ({ fr.extend (if t then args[3]! else args[4]!) step (size + 1) with argIdx := 0 })
  | .dite fr =>
    let args := fr.cur.getAppArgs
    let ls := fr.cur.getAppFn.constLevels!
    let step := mkAppN (mkConst (if t then ``dif_pos else ``dif_neg) ls) #[args[1]!, args[2]!, h, args[0]!, args[3]!, args[4]!]
    afterStep ({ fr.extend (mkApp (if t then args[3]! else args[4]!) h) step (size + 1) with argIdx := 0 })
  | .decide fr =>
    let args := fr.cur.getAppArgs
    let step := mkApp3 (mkConst (if t then ``decide_eq_true else ``decide_eq_false)) args[0]! args[1]! h
    afterStep ({ fr.extend (boolE t) step (size + 1) with argIdx := 0 })
  | .app _ => refuse "internal error: a truth value was returned to a frame that waits for a value"

def run (goal : Expr) : M Expr := do
  let mut ctrl : Ctrl := .evalProp goal
  let mut result : Option Expr := none
  repeat
    match ctrl with
    | .eval e ty lvl => ctrl ← doEval e ty lvl
    | .cont fr => ctrl ← doCont fr
    | .ret v prf size =>
      match ← pop with
      | some (.app fr) => ctrl ← resume fr v prf size
      | _ => refuse "internal error: a value was returned to a frame that does not wait for one"
    | .evalProp c => ctrl ← doEvalProp c
    | .retProp t h size =>
      match ← pop with
      | none =>
        unless t do refuse "the statement evaluates to false"
        result := some h
        break
      | some fr => ctrl ← resumeProp fr t h size
  let some h := result | refuse "internal error: no result"
  return h

/-- A proof of the closed proposition `goal` made of small pieces named after `declName`.
Throws (and adds nothing) when it cannot. -/
def prove (declName : Name) (goal : Expr) : MetaM Expr := do
  let goal ← instantiateMVars goal
  if goal.hasFVar || goal.hasMVar || goal.hasLevelParam then
    throwError "stepper: the statement is not closed"
  let opts ← getOptions
  let cfg : Cfg := { declName, chunk := max 4 (stepper.chunk.get opts), valChunk := min 4096 (max 2 (stepper.valChunk.get opts)) }
  let env0 ← getEnv
  let t0 ← IO.monoNanosNow
  tryCatchRuntimeEx (do
    let (h, s) ← withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 0 }) <|
      ((run goal).run cfg).run ({ memoMin := max 1 (stepper.memoMin.get opts) } : St)
    if s.steps < stepper.minSteps.get opts then
      throwError "stepper: only {s.steps} steps; the kernel can do this in one piece"
    let t1 ← IO.monoNanosNow
    let ms := (t1 - t0).toFloat / 1e6
    let kms := s.pieces.foldl (fun a p => a + p.ms) 0
    let maxMs := s.pieces.foldl (fun a p => max a p.ms) 0
    let maxSize := s.pieces.foldl (fun a p => max a p.size) 0
    let nThm := (s.pieces.filter (·.kind == "step")).size
    let nVal := (s.pieces.filter (·.kind == "val")).size
    let line := s!"\{\"decl\": \"{declName}\", \"steps\": {s.steps}, \"steps_saved_by_memo\": {s.credit}, \"theorems\": {nThm}, \"values\": {nVal}, \"max_piece_nodes\": {maxSize}, \"stepper_ms\": {ms}, \"kernel_ms_in_stepper\": {kms}, \"max_piece_kernel_ms\": {maxMs}, \"max_stack\": {s.maxStack}, \"memo_hits\": {s.memoHits}, \"chunk\": {cfg.chunk}, \"val_chunk\": {cfg.valChunk}}"
    let path := stepper.stats.get opts
    if path != "" then
      let hnd ← IO.FS.Handle.mk path .append
      hnd.putStrLn line
      for p in s.pieces do
        hnd.putStrLn s!"\{\"piece\": \"{p.name}\", \"kind\": \"{p.kind}\", \"nodes\": {p.size}, \"kernel_ms\": {p.ms}}"
    if stepper.verbose.get opts then
      logInfo m!"stepper: {line}"
    return h) fun ex => do
    setEnv env0
    throw ex

end Stepper

/-! ## Front ends -/

open Lean Elab Tactic in
/-- `step_decide` proves a closed decidable statement like `decide +kernel` does, in small pieces. -/
elab "step_decide" : tactic => do
  closeMainGoalUsing `step_decide fun goal _ => do
    let declName := (← Term.getDeclName?).getD `_stepper
    Stepper.prove declName goal

open Lean Elab Tactic in
/-- With `set_option stepper.enable true`, the unchanged source `by decide +kernel` gets the stepped
proof; on refusal the stock tactic runs and the reason is reported. -/
@[tactic Lean.Parser.Tactic.decide] def evalDecideStepped : Tactic := fun stx => do
  unless Stepper.stepper.enable.get (← getOptions) do throwUnsupportedSyntax
  let cfg ← elabDecideConfig stx[1]
  unless cfg.kernel do throwUnsupportedSyntax
  let s ← saveState
  tryCatchRuntimeEx (do
    closeMainGoalUsing `decide fun goal _ => do
      let declName := (← Term.getDeclName?).getD `_stepper
      Stepper.prove declName goal) fun ex => do
    if ex.isInterrupt then throw ex
    s.restore
    logInfo m!"{ex.toMessageData}\nstepper: the original proof is kept"
    -- (if the stock tactic fails too, Lean reports the stock error and the note above is lost)
    evalDecideCore `decide cfg

namespace Stepper

/-- Is `e` one of the proof shapes that stand for a single kernel computation:
`of_decide_eq_true (Eq.refl true)`, `Eq.refl _`, or an auxiliary theorem whose proof is one? -/
partial def oneComputation (env : Environment) (e : Expr) : Bool :=
  match_expr e with
  | of_decide_eq_true _ _ h => oneComputation env h
  | id _ h => oneComputation env h
  | Eq.refl _ _ => true
  | rfl _ _ => true
  | _ =>
    match e with
    | .const c _ =>
      match env.find? c with
      | some (.thmInfo v) => oneComputation env v.value
      | _ => false
    | .mdata _ e => oneComputation env e
    | _ => false

end Stepper

open Lean Elab Command in
/-- `step_theorem T`: the route over a compiled environment. `T` is an existing theorem (typically
compiled with the kernel off) whose proof is one kernel computation; this adds `T._stepped` with the
same statement and a proof in small pieces, or fails saying why. -/
elab "step_theorem " id:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let .thmInfo tv ← getConstInfo n | throwError "stepper: {n} is not a theorem"
  unless Stepper.oneComputation (← getEnv) tv.value do
    throwError "stepper: the proof of {n} is not a single kernel computation (`decide` or `rfl`)"
  unless tv.levelParams.isEmpty do throwError "stepper: {n} has universe parameters"
  let h ← Stepper.prove n tv.type
  let name := Name.str n "_stepped"
  withOptions (Elab.async.set · false) <|
    addDecl (.thmDecl { name, levelParams := [], type := tv.type, value := h })
