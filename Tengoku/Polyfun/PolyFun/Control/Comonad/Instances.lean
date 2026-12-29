/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import Tengoku.Polyfun.PolyFun.Control.Comonad.Basic
public import Tengoku

/-!
# Instances of Comonads

Comonad, `Coapplicative`, and lawfulness instances for a range of concrete functors,
together with two comonad transformers and Day convolution.

## Main definitions

* `NonEmptyList`: a list with a distinguished head, carrying the non-empty-tails comonad.
* `List.Zipper`: a list with a distinguished focus, carrying the zipper comonad.
* `EnvT`, `StoreT`: the environment and store comonad transformers over a base comonad.
* `Day`: the Day convolution of two endofunctors.

The identity functor `Id`, products `Prod ε`, and streams `Stream'` also receive their
comonad instances here.
-/

@[expose] public section namespace Tengoku.Polyfun end Tengoku.Polyfun open Tengoku.Polyfun
local infixl:60 " <@> " => Coseq.coseq
local infixl:60 " <@ "  => CoseqLeft.coseqLeft
local infixl:60 " @> "  => CoseqRight.coseqRight


universe u v -- Declare universes

namespace Id

instance : Extract Id where
  extract := id

instance : Extend Id where
  extend wx f := f wx

instance : Coseq Id where
  coseq wx wy := (wx, wy)

instance : Coapplicative Id where
  -- Functor instance is already available for Id

instance : Comonad Id where
  -- Relies on default map implementation `extend wa (f ∘ extract)`

-- Lawfulness Proofs for Id

end Id

namespace Prod

variable {ε : Type u}

instance : Extract (Prod ε) where
  extract := Prod.snd -- Extract the value part

instance : Extend (Prod ε) where
  extend wx f := (wx.1, f wx) -- Keep the environment, compute new value from old context

local instance instFunctorProd : Functor (Prod ε) where -- Need Functor explicitly for Coapplicative
  map f wx := (wx.1, f wx.2)

instance : Coseq (Prod ε) where
  coseq wx wy := (wx.1, (wx.2, wy.2)) -- Environment must match, assume wx.1 = wy.1 implicitly
  -- Note: A stricter version might require `wx.1 = wy.1` as a hypothesis.

-- Let Lean synthesize from base instances and defaults
instance : Coapplicative (Prod ε) where
  -- Functor, Extract, Coseq instances are defined above.
  -- coseqLeft and coseqRight will use the defaults from Coapplicative class definition.

-- Let Lean synthesize from base instances
instance : Comonad (Prod ε) where
  -- Coapplicative and Extend instances are defined above.
  -- map will use the default from Comonad class definition.

-- Lawfulness Proofs for Prod ε

end Prod
attribute [local instance] Prod.instFunctorProd

-- Definition of NonEmptyList --

/-- A list guaranteed to have at least one element.-/
structure _root_.Tengoku.Polyfun.NonEmptyList (α : Type u) where
  /-- The guaranteed first element.-/
  head : α
  /-- The remaining, possibly empty, elements.-/
  tail : List α

deriving Repr, DecidableEq

-- The `prec` precedence argument is mandated by the `Repr.reprPrec` interface but is
-- unused for this structure (there is no infix form to disambiguate), so the derived
-- `repr` legitimately ignores it.
attribute [nolint unusedArguments] instReprNonEmptyList.repr

namespace Tengoku.Polyfun.NonEmptyList
variable {α β : Type u} -- Declare universes here

/-- Convert a `NonEmptyList` to a `List`.-/
def toList (nel : NonEmptyList α) : List α := nel.head :: nel.tail

/-- Create a `NonEmptyList` from a `List` if it's non-empty.-/
def fromList? : List α → Option (NonEmptyList α)
  | [] => none
  | h :: t => some ⟨h, t⟩

/-- Map a function over a `NonEmptyList`.-/
def map (f : α → β) : NonEmptyList α → NonEmptyList β
  | ⟨h, t⟩ => ⟨f h, List.map f t⟩

-- Need LawfulFunctor instance for this map later

/-- Get the head of the `NonEmptyList` (extract).-/
@[simp] def headNel (nel : NonEmptyList α) : α := nel.head

/-- Zip two `NonEmptyList`s. The resulting list length is the minimum of the two input lengths.-/
def zip : NonEmptyList α → NonEmptyList β → NonEmptyList (α × β)
  | ⟨h₁, t₁⟩, ⟨h₂, t₂⟩ => ⟨(h₁, h₂), List.zip t₁ t₂⟩

/-- Generate the non-empty list of non-empty tails of a `NonEmptyList`.-/
def tails : NonEmptyList α → NonEmptyList (NonEmptyList α)
  | nel@⟨_, t⟩ =>
    -- The first element of the tails is always the original list
    let head_tail : NonEmptyList α := nel
    -- The rest are the tails of the tail, mapped via fromList?
    let rest_tails_list : List (NonEmptyList α) :=
      List.filterMap NonEmptyList.fromList? (List.tails t)
    ⟨head_tail, rest_tails_list⟩ -- Construct the NonEmptyList directly

/--
@isnad1 id=eq.0h2v.s3.7fb4de2c0b9a from=translated src=- shape=340c1cd1 vocab=e5614fc8
-/
@[simp]
theorem head_tails_eq (s : NonEmptyList α) : (tails s).head = s := by
  cases s; simp [tails] -- Use cases and simp

end Tengoku.Polyfun.NonEmptyList

-- Define instances for Stream
namespace Stream'
variable {α β γ : Type u}

local instance instFunctorStream : Functor Stream' where
  map := Stream'.map

instance : Extract Stream' where
  extract := Stream'.head

instance : Extend Stream' where
  extend s f := fun n => f (Stream'.drop n s)

instance : Coseq Stream' where
  coseq := Stream'.zip Prod.mk -- Provide Prod.mk

instance : CoseqLeft Stream' where
  coseqLeft s₁ _ := s₁

instance : CoseqRight Stream' where
  coseqRight _ s₂ := s₂

instance : Coapplicative Stream' where

instance : Comonad Stream' where

-- Lawfulness Proofs for Stream'

end Stream'
attribute [local instance] Stream'.instFunctorStream

-- Define instances for NonEmptyList
namespace Tengoku.Polyfun.NonEmptyList
variable {α β γ : Type u}

-- Helper theorem for LawfulFunctor
/--
@isnad1 id=eq.0h6v.s5.eb2c5121f7d9 from=translated src=- shape=22758407 vocab=bad7de3e
-/
theorem map_map (g : α → β) (h : β → γ) (nel : NonEmptyList α) :
    map h (map g nel) = map (h ∘ g) nel := by
  cases nel; simp [map, List.map_map]

instance : Functor NonEmptyList where
  map := NonEmptyList.map

instance : Extract NonEmptyList where
  extract := NonEmptyList.headNel -- Use defined head

instance : Extend NonEmptyList where
  extend s f := NonEmptyList.map f (NonEmptyList.tails s) -- Use defined tails

instance : Coseq NonEmptyList where
  coseq := NonEmptyList.zip -- Use defined zip

instance : Coapplicative NonEmptyList where
  -- Uses Functor, Extract, Coseq defined above

instance : Comonad NonEmptyList where
  -- Uses Coapplicative and Extend defined above

-- Lawfulness proofs for NonEmptyList

/--
@isnad1 id=eq.0h4v.s5.85d2ce57101b from=translated src=- shape=5805ed6f vocab=940c473a
-/
theorem filterMap_fromList?_tails_map_list (f : α → β) (l : List α) :
    List.filterMap NonEmptyList.fromList? (List.tails (List.map f l)) =
    List.map (map f) (List.filterMap NonEmptyList.fromList? (List.tails l)) := by
  induction l with
  | nil => rfl
  | cons h t ih => simp [List.tails, fromList?, map, ih]

/--
@isnad1 id=eq.0h4v.s5.7dd099d1d1a8 from=translated src=- shape=dccb516d vocab=114b489e
-/
theorem tails_map (f : α → β) (nel : NonEmptyList α) :
    tails (map f nel) = map (map f) (tails nel) := by
  obtain ⟨h, t⟩ := nel
  simp only [tails, map]; congr 1
  exact filterMap_fromList?_tails_map_list f t

/--
@isnad1 id=eq.0h2v.s5.e0e2cf9e8135 from=translated src=- shape=39ba93c9 vocab=929fd875
-/
theorem filterMap_fromList?_tails_tails (l : List α) :
    List.filterMap NonEmptyList.fromList? (List.tails
      (List.filterMap NonEmptyList.fromList? (List.tails l))) =
    List.map tails (List.filterMap NonEmptyList.fromList? (List.tails l)) := by
  induction l with
  | nil => rfl
  | cons h t ih => simp only [List.tails, List.filterMap, fromList?, List.map, tails, ih]

/--
@isnad1 id=eq.0h2v.s4.b1f5fca102c6 from=translated src=- shape=a7143c91 vocab=114b489e
-/
theorem tails_tails (nel : NonEmptyList α) : tails (tails nel) = map tails (tails nel) := by
  obtain ⟨h, t⟩ := nel
  simp only [tails, map]; congr 1
  exact filterMap_fromList?_tails_tails t

end Tengoku.Polyfun.NonEmptyList

-- Definition of List.Zipper --

/-- Represents a List with a distinguished element ('focus'), and elements to the left and right.
    The list `left` is typically stored reversed for efficient modification near the focus.-/
structure List.Zipper (α : Type u) where
  /-- Elements to the left of the focus, stored reversed for efficient edits near the focus.-/
  left : List α
  /-- The focused (distinguished) element.-/
  focus : α
  /-- Elements to the right of the focus.-/
  right  : List α

deriving Repr, DecidableEq

-- The `prec` precedence argument is mandated by the `Repr.reprPrec` interface but is
-- unused for this structure (there is no infix form to disambiguate), so the derived
-- `repr` legitimately ignores it.
attribute [nolint unusedArguments] List.instReprZipper.repr

-- Define instances for List.Zipper
namespace List.Zipper
variable {α β γ : Type u}

/-- Map a function over the elements of the Zipper.-/
@[simp]
def map (f : α → β) (z : Zipper α) : Zipper β :=
  ⟨ List.map f z.left, f z.focus, List.map f z.right ⟩

/-- Extract the focused element.-/
@[simp]
def extract (z : Zipper α) : α := z.focus

/-- Move the focus one position to the left, if possible.-/
def moveLeft : Zipper α → Option (Zipper α)
  | ⟨[], _, _⟩ => none
  | ⟨l :: ls, f, rs⟩ => some ⟨ls, l, f :: rs⟩

/-- Move the focus one position to the right, if possible.-/
def moveRight : Zipper α → Option (Zipper α)
  | ⟨_, _, []⟩ => none
  | ⟨ls, f, r :: rs⟩ => some ⟨f :: ls, r, rs⟩

/-- Generate all zippers obtained by iterating left moves.-/
def iterateLeft : Zipper α → List (Zipper α)
  | ⟨[], _, _⟩ => []
  | ⟨l :: ls, f, rs⟩ =>
    let z' := ⟨ls, l, f :: rs⟩
    z' :: iterateLeft z'
termination_by z => z.left.length

/-- Generate all zippers obtained by iterating right moves.-/
def iterateRight : Zipper α → List (Zipper α)
  | ⟨_, _, []⟩ => []
  | ⟨ls, f, r :: rs⟩ =>
    let z' := ⟨f :: ls, r, rs⟩
    z' :: iterateRight z'
termination_by z => z.right.length

/-- Duplicate the zipper: create a zipper of zippers, one for each position.-/
@[simp]
def duplicate (z : Zipper α) : Zipper (Zipper α) :=
  ⟨iterateLeft z, z, iterateRight z⟩

/--
@isnad1 id=eq.0h6v.s5.d10e46f21b50 from=translated src=- shape=22758407 vocab=78e41071
-/
theorem map_comp (f : α → β) (g : β → γ) (z : Zipper α) :
    map g (map f z) = map (g ∘ f) z := by
  cases z; simp [map, List.map_map]

/--
@isnad1 id=eq.0h4v.s4.8b32bbc4e376 from=translated src=- shape=3272dde9 vocab=f4638129
-/
theorem iterateLeft_map_extract (ls : List α) (f : α) (rs : List α) :
    List.map Zipper.extract (iterateLeft ⟨ls, f, rs⟩) = ls := by
  induction ls generalizing f rs with
  | nil => simp [iterateLeft]
  | cons l ls' ih => simp [iterateLeft, extract, ih]

/--
@isnad1 id=eq.0h4v.s4.6d6eb58ac297 from=translated src=- shape=a87cb8cc vocab=0aedadba
-/
theorem iterateRight_map_extract (ls : List α) (f : α) (rs : List α) :
    List.map Zipper.extract (iterateRight ⟨ls, f, rs⟩) = rs := by
  induction rs generalizing ls f with
  | nil => simp [iterateRight]
  | cons r rs' ih => simp [iterateRight, extract, ih]

/--
@isnad1 id=eq.0h6v.s5.2910398d7ad0 from=translated src=- shape=36be83d6 vocab=aff349d9
-/
theorem iterateLeft_map (f : α → β) (ls : List α) (c : α) (rs : List α) :
    iterateLeft (map f ⟨ls, c, rs⟩) = List.map (map f) (iterateLeft ⟨ls, c, rs⟩) := by
  induction ls generalizing c rs with
  | nil => simp [iterateLeft]
  | cons l ls' ih => simp only [map, iterateLeft, List.map]; exact congrArg _ (ih l (c :: rs))

/--
@isnad1 id=eq.0h6v.s5.88d303b2fb07 from=translated src=- shape=36be83d6 vocab=40c5f51f
-/
theorem iterateRight_map (f : α → β) (ls : List α) (c : α) (rs : List α) :
    iterateRight (map f ⟨ls, c, rs⟩) = List.map (map f) (iterateRight ⟨ls, c, rs⟩) := by
  induction rs generalizing ls c with
  | nil => simp [iterateRight]
  | cons r rs' ih => simp only [map, iterateRight, List.map]; exact congrArg _ (ih (c :: ls) r)

/--
@isnad1 id=eq.0h6v.s5.5a36814acdf6 from=translated src=- shape=c7892ab9 vocab=f1257995
-/
theorem duplicate_map (f : α → β) (l : List α) (c : α) (r : List α) :
    duplicate (map f ⟨l, c, r⟩) = map (map f) (duplicate ⟨l, c, r⟩) := by
  simp only [duplicate, map]
  congr 1
  · exact iterateLeft_map f l c r
  · exact iterateRight_map f l c r

/--
@isnad1 id=eq.0h4v.s5.c0032ae8364e from=translated src=- shape=a45d3a26 vocab=10f65d6e
-/
theorem iterateLeft_duplicate (ls : List α) (c : α) (rs : List α) :
    iterateLeft ⟨iterateLeft ⟨ls, c, rs⟩, ⟨ls, c, rs⟩, iterateRight ⟨ls, c, rs⟩⟩ =
    List.map duplicate (iterateLeft ⟨ls, c, rs⟩) := by
  induction ls generalizing c rs with
  | nil => simp [iterateLeft]
  | cons l ls' ih =>
    simp only [iterateLeft, List.map]
    congr 1
    · simp [duplicate, iterateRight]
    · convert ih l (c :: rs) using 2; simp [iterateRight]

/--
@isnad1 id=eq.0h4v.s5.77192a1e0aa8 from=translated src=- shape=f9efa9c9 vocab=10f65d6e
-/
theorem iterateRight_duplicate (ls : List α) (c : α) (rs : List α) :
    iterateRight ⟨iterateLeft ⟨ls, c, rs⟩, ⟨ls, c, rs⟩, iterateRight ⟨ls, c, rs⟩⟩ =
    List.map duplicate (iterateRight ⟨ls, c, rs⟩) := by
  induction rs generalizing ls c with
  | nil => simp [iterateRight]
  | cons r rs' ih =>
    simp only [iterateRight, List.map]
    congr 1
    · simp [duplicate, iterateLeft]
    · convert ih (c :: ls) r using 2; simp [iterateLeft]

/--
@isnad1 id=eq.0h4v.s5.34ef2a465ada from=translated src=- shape=b2d009b9 vocab=f1257995
-/
theorem duplicate_duplicate (l : List α) (c : α) (r : List α) :
    duplicate (duplicate ⟨l, c, r⟩) = map duplicate (duplicate ⟨l, c, r⟩) := by
  simp only [duplicate, map]
  congr 1
  · exact iterateLeft_duplicate l c r
  · exact iterateRight_duplicate l c r

/--
@isnad1 id=eq.0h4v.s5.df2fb2fe83c2 from=translated src=- shape=dccb516d vocab=00582b88
-/
theorem duplicate_map' (f : α → β) (z : Zipper α) :
    duplicate (map f z) = map (map f) (duplicate z) := by
  cases z; exact duplicate_map _ _ _ _

/--
@isnad1 id=eq.0h2v.s4.b53b1937eed2 from=translated src=- shape=a7143c91 vocab=00582b88
-/
theorem duplicate_duplicate' (z : Zipper α) :
    duplicate (duplicate z) = map duplicate (duplicate z) := by
  cases z; exact duplicate_duplicate _ _ _

/-- Pair two zippers element-wise, truncating to the shorter side.-/
def coseq (za : Zipper α) (zb : Zipper β) : Zipper (α × β) :=
  ⟨List.zip za.left zb.left, (za.focus, zb.focus), List.zip za.right zb.right⟩

-- Instances (referencing the definitions above)

instance : Functor Zipper where
  map := map

instance : Extract Zipper where
  extract := extract

instance : Extend Zipper where
  extend z f := map f (duplicate z)

instance : Coapplicative Zipper where
  coseq := coseq

instance : Comonad Zipper where
  -- Uses Coapplicative and Extend defined above

-- Lawfulness proofs for List.Zipper

end List.Zipper

/-! ## Comonad Transformers -/

-- Declare universes such that the arguments to w fit its expected input type
universe u₁ u₂ v₂

/-- The Environment Comonad Transformer `EnvT`.
    Adds a static environment `e` to a base comonad `w`.-/
-- Here, `a` must fit into w's input universe `u₂`.
structure _root_.Tengoku.Polyfun.EnvT (e : Type u₁) (w : Type u₂ → Type v₂) (a : Type u₂) where
  /-- The underlying comonadic value, potentially dependent on the environment
  (though often not directly).-/
  runEnvT : w a
  /-- The environment value. Stored alongside, but conceptually outside the base comonad `w`.-/
  env : e

namespace Tengoku.Polyfun.EnvT

variable {e : Type u₁} {w : Type u₂ → Type v₂}

-- Functor instance
instance instFunctor [Functor w] : Functor (EnvT e w) where
  map f envt := { runEnvT := Functor.map f envt.runEnvT, env := envt.env }

-- Extract instance
instance instExtract [Extract w] : Extract (EnvT e w) where
  extract envt := Extract.extract envt.runEnvT

-- Extend instance
instance instExtend [Extend w] : Extend (EnvT e w) where
  extend envt k := {
    runEnvT := Extend.extend envt.runEnvT (fun w'a => k { runEnvT := w'a, env := envt.env })
    env := envt.env
  }

-- Duplicate definition (derived from extend)
-- def duplicate [Extend w] {a : Type u₂} (envt : EnvT e w a) : EnvT e w (EnvT e w a) :=
--   extend envt id

-- Coseq instance (Requires Coseq w)
-- Note: This assumes the environments are the same, which is typical usage.
-- A stricter version might require envt_a.env = envt_b.env.
instance instCoseq [Coseq w] : Coseq (EnvT e w) where
  coseq envt_a envt_b := { runEnvT := Coseq.coseq envt_a.runEnvT envt_b.runEnvT, env := envt_a.env }

-- Coapplicative instance
instance instCoapplicative [Coapplicative w] : Coapplicative (EnvT e w) where
  -- Uses instFunctor, instExtract, instCoseq defined above
  -- coseqLeft and coseqRight use default implementations

-- Comonad instance
instance instComonad [Comonad w] : Comonad (EnvT e w) where
  -- Uses instCoapplicative and instExtend defined above
  -- map uses default implementation: extend envt (fun wa => f (extract wa))

-- Lawfulness proofs, derived from the base comonad `w`

end Tengoku.Polyfun.EnvT

/-- The Store Comonad Transformer `StoreT`.
    Adds a positional state `s` to a base comonad `w`, where `w` contains a function
    that depends on the state `s` to produce the value `a`.-/
-- Here, `s → a` must fit into w's input universe `u₂`. This requires both `s`
-- and `a` to be in `u₂`.
structure _root_.Tengoku.Polyfun.StoreT (s : Type u₂) (w : Type u₂ → Type v₂) (a : Type u₂) where
  /-- The underlying comonadic value, which contains the function to produce `a` from `s`.-/
  runStoreT : w (s → a)
  /-- The current state or position.-/
  pos : s

namespace Tengoku.Polyfun.StoreT

variable {s : Type u₂} {w : Type u₂ → Type v₂}

-- Functor instance
instance instFunctor [Functor w] : Functor (StoreT s w) where
  map f storet := { runStoreT := Functor.map (fun g => f ∘ g) storet.runStoreT, pos := storet.pos }

-- Extract instance
instance instExtract [Comonad w] : Extract (StoreT s w) where
  extract storet := Extract.extract storet.runStoreT storet.pos

-- Extend instance
instance instExtend [Comonad w] : Extend (StoreT s w) where
  extend storet k := {
    runStoreT := Extend.extend storet.runStoreT (fun w'sa s' => k { runStoreT := w'sa, pos := s' })
    pos := storet.pos
  }

-- Duplicate definition (derived from extend)
-- def duplicate [Comonad w] {a : Type u₂} (storet : StoreT s w a) : StoreT s w (StoreT s w a) :=
--   extend storet id

-- Coseq instance (Requires Comonad w for map/coseq)
instance instCoseq [Comonad w] : Coseq (StoreT s w) where
  coseq storet_a storet_b :=
    let run_ab := Coseq.coseq storet_a.runStoreT storet_b.runStoreT -- w ((s → a) × (s → b))
    let run_prod_s := Functor.map (fun (f, g) s' => (f s', g s')) run_ab -- w (s → a × b)
    { runStoreT := run_prod_s, pos := storet_a.pos }
    -- Keep first position? Or combine? Let's keep first.

-- Coapplicative instance
instance instCoapplicative [Comonad w] : Coapplicative (StoreT s w) where
  -- Uses instFunctor, instExtract, instCoseq defined above

-- Comonad instance
instance instComonad [Comonad w] : Comonad (StoreT s w) where
  -- Uses instCoapplicative and instExtend defined above

-- Lawfulness proofs, derived from the base comonad `w`

end Tengoku.Polyfun.StoreT

/-! ## Day convolution -/

universe u₃

/--
The Day convolution of two endofunctors.

The endofunctor restriction is intentional: the comonadic `extend` for Day
uses `extend` on the component functors, producing values in `f (f α)` and
`g (g β)`. Those must again be valid input types for `f` and `g`.-/
structure _root_.Tengoku.Polyfun.Day (f : Type u₁ → Type u₁) (g : Type u₂ → Type u₂) (a : Type u₃) where
  /-- The underlying type for the first functor component.-/
  {α : Type u₁}
  /-- The underlying type for the second functor component.-/
  {β : Type u₂}
  /-- The function combining elements from the underlying types.-/
  map' : α → β → a
  /-- The value from the first functor.-/
  fa : f α
  /-- The value from the second functor.-/
  gb : g β

namespace Tengoku.Polyfun.Day

variable {f : Type u₁ → Type u₁} {g : Type u₂ → Type u₂}

instance instFunctor : Functor (Day f g) where
  map {a b : Type u₃} (k : a → b) (day : Day f g a) : Day f g b :=
    ⟨fun (x : day.α) (y : day.β) => k (day.map' x y), day.fa, day.gb⟩

/--
@isnad1 id=eq.0h10v.s6.a29ca4baf045 from=translated src=- shape=017fcab7 vocab=a9bfe689
-/
@[simp]
theorem map_mk {α : Type u₁} {β : Type u₂} {a b : Type u₃}
    (k : a → b) (map' : α → β → a) (fa : f α) (gb : g β) :
  k <$> (⟨map', fa, gb⟩ : Day f g a) = ⟨fun x y => k (map' x y), fa, gb⟩ := rfl

/-- Extract the focused value from a Day convolution.-/
def extract [Extract f] [Extract g] {a : Type u₃} (day : Day f g a) : a :=
  day.map' (Extract.extract day.fa) (Extract.extract day.gb)

/-- Extend over a Day convolution by extending both component comonads.-/
def extend [Comonad f] [Comonad g] {a b : Type u₃}
    (day : Day f g a) (k : Day f g a → b) : Day f g b :=
  ⟨fun fa gb => k ⟨day.map', fa, gb⟩, Extend.extend day.fa id, Extend.extend day.gb id⟩

/-- Duplicate a Day convolution.-/
def duplicate [Comonad f] [Comonad g] {a : Type u₃} (day : Day f g a) :
    Day f g (Day f g a) :=
  ⟨fun fa gb => ⟨day.map', fa, gb⟩, Extend.extend day.fa id, Extend.extend day.gb id⟩

/-- Pair two Day convolutions componentwise.-/
def coseq [Coseq f] [Coseq g] {a b : Type u₃} (day_a : Day f g a)
    (day_b : Day f g b) : Day f g (a × b) :=
  let map_c := fun (x : day_a.α × day_b.α) (y : day_a.β × day_b.β) =>
    (day_a.map' x.1 y.1, day_b.map' x.2 y.2)
  ⟨map_c, Coseq.coseq day_a.fa day_b.fa, Coseq.coseq day_a.gb day_b.gb⟩

instance instCoseq [Coseq f] [Coseq g] : Coseq (Day f g) where
  coseq := coseq

instance [Comonad f] [Comonad g] : Comonad (Day f g) where
  extract := extract
  extend := extend
  coseq := coseq

end Tengoku.Polyfun.Day
-- Tengoku: 2 registration(s) of this module made local so they do not change other libraries (generated)
-- Tengoku: root names of this library moved to Tengoku.Polyfun so they do not collide with other libraries (generated)
