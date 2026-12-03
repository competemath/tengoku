/- UNTRUSTED. The loader for the part files that `step_emit` (Stepper.lean) writes.

A part file is an ordinary Lean module: imports, then one command per piece,

    stepper_piece "<one declaration, written as a numbered list of its sub-terms>"

The command decodes the text into a `Declaration` (a theorem or a definition) and hands it to
`addDecl`, so Lean's kernel checks every piece when the part is compiled, exactly as for a declaration
written by hand. Nothing here is trusted: a wrong or damaged text gives a declaration the kernel
refuses.

Why not plain source text for the proofs: see README.md, section 9.2.

Format. Tokens separated by one space. Each table instruction appends one entry to one of three
tables (names, universe levels, terms); operands are indices into the tables.
  names   S p str | X p hHEX | I p num            (entry 0 is the anonymous name)
  levels  Lz | Ls l | Lm a b | Li a b | Lp n
  terms   b i | o l | c n k l₁…l_k | a f x | l n t b bi | p n t b bi | z n t v b | n num | s hHEX | j n i e
          (bi: 0 explicit, 1 implicit, 2 strict implicit, 3 instance; annotations (`mdata`) are dropped)
  last    T name k p₁…p_k type value     theorem
          D name k p₁…p_k type value     definition, unfolded eagerly (the value names of the stepper)
          G name k p₁…p_k type value h   definition with unfolding height h
          Q name k p₁…p_k type value     definition never unfolded by choice
(The stepper uses the same tables, with other closing instructions, for the part of its stack that it
keeps on disk.) -/
import Lean.Elab.Command
open Lean Elab Command

namespace StepLoad

def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else c.toNat - 87

/-- `hHEX` ↦ the string whose UTF-8 bytes are `HEX`. -/
def unhex (s : String) : String := Id.run do
  let cs := (s.toList.drop 1).toArray
  let mut bytes := ByteArray.empty
  let mut i := 0
  while i + 1 < cs.size do
    bytes := bytes.push (UInt8.ofNat (hexVal cs[i]! * 16 + hexVal cs[i+1]!))
    i := i + 2
  return (String.fromUTF8? bytes).getD ""

def tok (toks : Array String) (j : Nat) : Except String String :=
  match toks[j]? with
  | some t => pure t
  | none => throw "the text ends too early"

def num (toks : Array String) (j : Nat) : Except String Nat := do
  let t ← tok toks j
  match t.toNat? with
  | some n => pure n
  | none => throw s!"'{t}' is not a number"

def binfo : Nat → BinderInfo
  | 1 => .implicit | 2 => .strictImplicit | 3 => .instImplicit | _ => .default

/-- Entry number `toks[j]` of a table. -/
def entry {α} (table : Array α) (toks : Array String) (j : Nat) : Except String α := do
  match table[← num toks j]? with
  | some x => pure x
  | none => throw "an entry is used before it is made"

/-- The three tables, and what the closing instructions produced. -/
structure Tables (α : Type) where
  names  : Array Name := #[.anonymous]
  levels : Array Level := #[]
  exprs  : Array Expr := #[]
  made   : Array α := #[]

/-- Read one text. Table instructions extend the tables; any other instruction is handed to `other`
(with the tables so far and its position), which returns what it makes and how many tokens it used. -/
def read {α} (tb : Tables α) (s : String)
    (other : Array Name → Array Level → Array Expr → Array String → Nat → Except String (α × Nat)) :
    Except String (Tables α) := do
  let toks := (s.splitOn " ").toArray
  let ⟨names, levels, exprs, made⟩ := tb
  let mut names := names
  let mut levels := levels
  let mut exprs := exprs
  let mut made := made
  let mut i := 0
  while i < toks.size do
    let op := toks[i]!
    match op with
    | "" => i := i + 1
    | "S" => names := names.push (.str (← entry names toks (i+1)) (← tok toks (i+2))); i := i + 3
    | "X" => names := names.push (.str (← entry names toks (i+1)) (unhex (← tok toks (i+2)))); i := i + 3
    | "I" => names := names.push (.num (← entry names toks (i+1)) (← num toks (i+2))); i := i + 3
    | "Lz" => levels := levels.push .zero; i := i + 1
    | "Ls" => levels := levels.push (.succ (← entry levels toks (i+1))); i := i + 2
    | "Lm" => levels := levels.push (.max (← entry levels toks (i+1)) (← entry levels toks (i+2))); i := i + 3
    | "Li" => levels := levels.push (.imax (← entry levels toks (i+1)) (← entry levels toks (i+2))); i := i + 3
    | "Lp" => levels := levels.push (.param (← entry names toks (i+1))); i := i + 2
    | "b" => exprs := exprs.push (.bvar (← num toks (i+1))); i := i + 2
    | "o" => exprs := exprs.push (.sort (← entry levels toks (i+1))); i := i + 2
    | "c" =>
      let n ← entry names toks (i+1)
      let k ← num toks (i+2)
      let mut ls := #[]
      for j in [0:k] do ls := ls.push (← entry levels toks (i+3+j))
      exprs := exprs.push (.const n ls.toList); i := i + 3 + k
    | "a" => exprs := exprs.push (.app (← entry exprs toks (i+1)) (← entry exprs toks (i+2))); i := i + 3
    | "l" => exprs := exprs.push (.lam (← entry names toks (i+1)) (← entry exprs toks (i+2)) (← entry exprs toks (i+3)) (binfo (← num toks (i+4)))); i := i + 5
    | "p" => exprs := exprs.push (.forallE (← entry names toks (i+1)) (← entry exprs toks (i+2)) (← entry exprs toks (i+3)) (binfo (← num toks (i+4)))); i := i + 5
    | "z" => exprs := exprs.push (.letE (← entry names toks (i+1)) (← entry exprs toks (i+2)) (← entry exprs toks (i+3)) (← entry exprs toks (i+4)) false); i := i + 5
    | "n" => exprs := exprs.push (.lit (.natVal (← num toks (i+1)))); i := i + 2
    | "s" => exprs := exprs.push (.lit (.strVal (unhex (← tok toks (i+1))))); i := i + 2
    | "j" => exprs := exprs.push (.proj (← entry names toks (i+1)) (← num toks (i+2)) (← entry exprs toks (i+3))); i := i + 4
    | _ =>
      let (x, used) ← other names levels exprs toks i
      made := made.push x
      i := i + used
  return { names, levels, exprs, made }

def decode (s : String) : Except String Declaration := do
  let tb ← read ({} : Tables Declaration) s fun names _ exprs toks i => do
    let op := toks[i]!
    unless op == "T" || op == "D" || op == "G" || op == "Q" do throw s!"unknown instruction '{op}'"
    let name ← entry names toks (i+1)
    let k ← num toks (i+2)
    let mut ps := #[]
    for j in [0:k] do ps := ps.push (← entry names toks (i+3+j))
    let type ← entry exprs toks (i+3+k)
    let value ← entry exprs toks (i+4+k)
    if op == "T" then
      return (.thmDecl { name, levelParams := ps.toList, type, value }, 5 + k)
    let (hints, extra) ← match op with
      | "G" => do pure (ReducibilityHints.regular (← num toks (i+5+k)).toUInt32, 1)
      | "Q" => pure (.opaque, 0)
      | _ => pure (.abbrev, 0)
    return (.defnDecl { name, levelParams := ps.toList, type, value, hints, safety := .safe }, 5 + k + extra)
  match tb.made with
  | #[d] => return d
  | _ => throw "the text must hold exactly one declaration"

/-- One piece: decode it and give it to the kernel through `addDecl`. -/
elab "stepper_piece " s:str : command => do
  match decode s.getString with
  | .error e => throwError "stepper_piece: {e}"
  | .ok d => liftCoreM <| withOptions (Elab.async.set · false) <| addDecl d

end StepLoad
