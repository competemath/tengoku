/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import Tengoku.Polyfun.PolyFun.Control.Monad.Free
public import Tengoku

/-!
# Continuation-passing free monad transformer

`FreeContT f m` is the Church / CPS encoding of the freer monad transformer
over an effect signature `f` and base monad `m`. It stores its universal
continuation-based eliminator rather than an inspectable syntax tree:

```lean
{r : Type u} →
  ({x : Type z} → f x → (x → m r) → m r) →
  (α → m r) → m r
```

The one-field structure keeps the CPS representation abstract enough for Lean
to recognize `FreeContT f m` as a monad application. `FreeContT.liftBind` and
`FreeContT.liftF` inject signature operations, while `MonadLift` injects base
monad computations. This makes the representation useful for direct
composition and interpretation; use `Cslib.FreeM` when programs must instead
be inspected or analyzed structurally.

Lean does not supply the parametricity principle needed to prove that every
inhabitant of this rank-2 type comes from inductive free syntax. Accordingly,
the conversions with `Cslib.FreeM` below form only an inductive-to-CPS-to-
inductive round trip, not an equivalence.
-/

@[expose] public section
namespace Tengoku.Polyfun end Tengoku.Polyfun open Tengoku.Polyfun 
universe u v w y z

/-- Church-encoded freer monad transformer.

An inhabitant interprets effect requests and pure results into `ContT r m` for
every result type `r`. Bind is therefore continuation composition and does not
traverse an intermediate syntax tree.-/
structure _root_.Tengoku.Polyfun.FreeContT (f : Type z → Type y) (m : Type u → Type v) (α : Type w) :
    Type (max (u + 1) v w y (z + 1)) where
  /-- Eliminate a Church-encoded computation with an effect handler and final
  continuation.-/
  run : {r : Type u} → ({x : Type z} → f x → ContT r m x) → ContT r m α

/-- Church-encoded freer monad, obtained by specializing the base monad to
`Id`.-/
abbrev _root_.Tengoku.Polyfun.FreeContM (f : Type z → Type y) (α : Type w) := FreeContT f Id.{u} α

namespace Tengoku.Polyfun.FreeContT

variable {f : Type z → Type y} {m : Type u → Type v} {α β : Type w}

/-- Church-encoded computations are equal when all their eliminations agree.
@isnad1 id=eq.1h5v.s6.95b42e0222f9 from=translated src=- shape=a6e9a58c vocab=ae64d58e
-/
@[ext]
theorem ext {x y : FreeContT f m α}
    (h : ∀ (r : Type u) (handleEff : {x : Type z} → f x → ContT r m x)
      (handlePure : α → m r), x.run handleEff handlePure = y.run handleEff handlePure) :
    x = y := by
  cases x with
  | mk x =>
    cases y with
    | mk y =>
      congr
      funext r handleEff handlePure
      exact h r handleEff handlePure

/-- Feed a pure value directly to the final continuation.-/
@[inline]
def pure (a : α) : FreeContT f m α :=
  ⟨fun _ handlePure => handlePure a⟩

/-- Inject an effect request together with its continuation.

Unlike monadic bind, the request result and final result may live in different
universes. This mirrors `Cslib.FreeM.liftBind`.-/
@[inline]
def liftBind {ι : Type z} (op : f ι) (next : ι → FreeContT f m α) : FreeContT f m α :=
  ⟨fun handleEff handlePure =>
    handleEff op fun result => (next result).run handleEff handlePure⟩

/-- Inject one effect request into the Church-encoded transformer.-/
@[inline]
def liftF {ι : Type z} (op : f ι) : FreeContT f m ι :=
  ⟨fun handleEff handlePure => handleEff op handlePure⟩

/-- Sequence two Church-encoded computations by composing their final
continuations.-/
@[inline]
def bind (x : FreeContT f m α) (g : α → FreeContT f m β) : FreeContT f m β :=
  ⟨fun handleEff handlePure =>
    x.run handleEff fun a => (g a).run handleEff handlePure⟩

/-- Lift a base-monad computation by sequencing it with the final
continuation.-/
@[inline]
def lift [Bind m] {α : Type u} (x : m α) : FreeContT f m α :=
  ⟨fun _ handlePure => x >>= handlePure⟩

/-- `FreeContT f m` is a monad for arbitrary `f` and `m`.-/
instance instMonad : Monad (FreeContT f m) where
  pure := pure
  bind := bind

/-- Lift computations from the base monad into the Church-encoded
transformer.-/
instance instMonadLift [Bind m] : MonadLift m (FreeContT f m) where
  monadLift := lift

/-- In a common result universe, `liftBind` is effect injection followed by
monadic bind.
@isnad1 id=eq.0h6v.s5.915bf93aa5ce from=translated src=- shape=9eca5625 vocab=d5b3b080
-/
@[simp]
theorem liftBind_eq {ι β : Type z} (op : f ι) (next : ι → FreeContT f m β) :
    liftBind op next = bind (liftF op) next :=
  rfl

/--
@isnad1 id=eq.0h7v.s5.c460da2cfe4f from=translated src=- shape=c2cedd7e vocab=0fc6a5d0
-/
@[simp]
theorem run_pure {r : Type u} (a : α)
    (handleEff : {x : Type z} → f x → ContT r m x) (handlePure : α → m r) :
    (pure a : FreeContT f m α).run handleEff handlePure = handlePure a :=
  rfl

/--
@isnad1 id=eq.0h9v.s6.edabae457b71 from=translated src=- shape=3e5aa05e vocab=ab56114c
-/
@[simp]
theorem run_liftBind {r : Type u} {ι : Type z} (op : f ι)
    (next : ι → FreeContT f m α) (handleEff : {x : Type z} → f x → ContT r m x)
    (handlePure : α → m r) :
    (liftBind op next).run handleEff handlePure =
      handleEff op fun result => (next result).run handleEff handlePure :=
  rfl

/--
@isnad1 id=eq.0h7v.s5.d16695e2e636 from=translated src=- shape=67475434 vocab=6c597cc8
-/
@[simp]
theorem run_liftF {r : Type u} {ι : Type z} (op : f ι)
    (handleEff : {x : Type z} → f x → ContT r m x) (handlePure : ι → m r) :
    (liftF op : FreeContT f m ι).run handleEff handlePure = handleEff op handlePure :=
  rfl

/--
@isnad1 id=eq.0h9v.s6.45dbbc95ae34 from=translated src=- shape=fd3b3194 vocab=c8a58be5
-/
@[simp]
theorem run_bind {r : Type u} (x : FreeContT f m α) (g : α → FreeContT f m β)
    (handleEff : {x : Type z} → f x → ContT r m x) (handlePure : β → m r) :
    (x >>= g).run handleEff handlePure =
      x.run handleEff fun a => (g a).run handleEff handlePure :=
  rfl

/--
@isnad1 id=eq.0h7v.s6.418cd1e27df0 from=translated src=- shape=14d4b6c7 vocab=d55af2a9
-/
@[simp]
theorem run_lift [Bind m] {r α : Type u} (x : m α)
    (handleEff : {x : Type z} → f x → ContT r m x) (handlePure : α → m r) :
    (lift x : FreeContT f m α).run handleEff handlePure = x >>= handlePure :=
  rfl

end Tengoku.Polyfun.FreeContT

variable {f : Type z → Type y} {α : Type w}
-- Tengoku: root names of this library moved to Tengoku.Polyfun so they do not collide with other libraries (generated)
