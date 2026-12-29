/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import Tengoku

/-!
# Monad algebras

This file contains two layers:

1. A minimal `MonadAlgebra` interface: a structure map `m α → α`, made Eilenberg-Moore
   by `LawfulMonadAlgebra`.
2. A Loom-style ordered monad algebra interface `MAlgOrdered` with `wp`/`triple`.

Public credit / attribution:
- Loom project: https://github.com/verse-lab/loom
- POPL 2026 paper: "Foundational Multi-Modal Program Verifiers", Vladimir Gladshtein, George
  Pîrlea, Qiyuan Zhao, Vitaly Kurin, and Ilya Sergey.
  DOI: https://doi.org/10.1145/3776719

The ordered monad algebra perspective (`MAlgOrdered`, `wp`, `triple`) in this file is adapted from
Loom's `MonadAlgebras` development.
-/

@[expose] public section
namespace Tengoku.Polyfun end Tengoku.Polyfun open Tengoku.Polyfun 
universe u v

/-- An algebra for a monad `m`: a structure map collapsing a monadic value `m α` into a plain
value of `α`.-/
class _root_.Tengoku.Polyfun.MonadAlgebra (m : Type u → Type v) where
  /-- The structure map of the algebra, collapsing `m α` into `α`.-/
  monadAlg {α : Type u} : m α → α

export MonadAlgebra (monadAlg)

/-- A monad algebra is lawful when its structure map is compatible with the monad's `pure` and
`bind`, making it an Eilenberg-Moore algebra.-/
class _root_.Tengoku.Polyfun.LawfulMonadAlgebra (m : Type u → Type v) [Monad m] [MonadAlgebra m] where
  monadAlg_pure {α : Type u} (a : α) : monadAlg (pure a : m α) = a
  monadAlg_bind {α β : Type u} (ma : m α) (mb : α → m β) :
    monadAlg (mb (monadAlg ma)) = monadAlg (ma >>= mb)

export LawfulMonadAlgebra (monadAlg_pure monadAlg_bind)

attribute [simp] monadAlg_pure monadAlg_bind

/-! ## Loom-style ordered monad algebras

### Automation contract

The `@[simp]` set here drives `wp` *inwards* through program structure until it meets a
leaf, mirroring the way core's monad simp set drives `bind` towards right-nested normal
form. Four lemmas carry it — `wp_pure`, `wp_bind`, `wp_map`, `wp_seq` — and each strictly
decreases the program argument to proper subprograms. Together they normalize the
fragment built from `pure`, `>>=`, `<$>`, and `<*>`.

Deliberately untagged: `wp_mono` and every `Triple` rule. They are not equations, and the
`Triple` rules are directed reasoning steps a user chooses, not normalizations. `wpExc` /
`wpOpt` keep their own leaf rules tagged but not their `_def` unfoldings, so goals stated
in terms of the honest two-postcondition combinators are not silently collapsed back into
the lossy `⊥`-based ones.

No `grind` annotations. `wp_bind` introduces a fresh higher-order argument
(`fun a => wp (f a) post`) on its right-hand side, which is exactly the shape that makes
`grind` saturate; `simp`'s inside-out rewriting handles it without that risk.
-/

/-- Ordered monad algebra interface used for quantitative WP/triple reasoning.-/
class _root_.Tengoku.Polyfun.MAlgOrdered (m : Type u → Type v) (l : Type u) [Monad m] [CompleteLattice l] where
  /-- The ordered algebra's structure map, collapsing `m l` into a lattice element `l`.-/
  μ : m l → l
  μ_pure : ∀ x : l, μ (pure x) = x
  μ_bind_mono {α : Type u} :
    ∀ (f g : α → m l), (∀ a, μ (f a) ≤ μ (g a)) →
      ∀ x : m α, μ (x >>= f) ≤ μ (x >>= g)

namespace Tengoku.Polyfun.MAlgOrdered

variable {m : Type u → Type v} {l : Type u} [Monad m] [CompleteLattice l] [MAlgOrdered m l]
variable {α β : Type u}

/-- Weakest precondition induced by `μ`.-/
def wp (x : m α) (post : α → l) : l :=
  MAlgOrdered.μ (x >>= fun a => pure (post a))

/-- Hoare-style triple induced by `wp`.-/
def Triple (pre : l) (x : m α) (post : α → l) : Prop :=
  pre ≤ wp x post

/--
@isnad1 id=eq.1h6v.s6.8690223e9654 from=translated src=- shape=239df5ff vocab=c3dfca14
-/
theorem μ_bind (x : m α) (f g : α → m l) (h : ∀ a, MAlgOrdered.μ (f a) = MAlgOrdered.μ (g a)) :
    MAlgOrdered.μ (x >>= f) = MAlgOrdered.μ (x >>= g) := by
  apply le_antisymm
  · exact MAlgOrdered.μ_bind_mono f g (fun a => by simp [h a]) x
  · exact MAlgOrdered.μ_bind_mono g f (fun a => by simp [h a]) x

/--
@isnad1 id=eq.0h5v.s5.c1b145fa9495 from=translated src=- shape=ef941daf vocab=f67bc850
-/
@[simp]
theorem wp_pure [LawfulMonad m] (x : α) (post : α → l) :
    wp (pure x : m α) post = post x := by
  simp [wp, MAlgOrdered.μ_pure]

/--
@isnad1 id=eq.0h7v.s6.63f7147118c5 from=translated src=- shape=9d4e74b2 vocab=c5ce89b7
-/
@[simp]
theorem wp_bind [LawfulMonad m] (x : m α) (f : α → m β) (post : β → l) :
    wp (x >>= f) post = wp x (fun a => wp (f a) post) := by
  unfold wp
  rw [bind_assoc]
  exact μ_bind
    x
    (fun a => f a >>= fun b => pure (post b))
    (fun a => pure (MAlgOrdered.μ (f a >>= fun b => pure (post b))))
    (fun a => by
      simpa using
        (MAlgOrdered.μ_pure
          (m := m) (l := l) (x := MAlgOrdered.μ (f a >>= fun b => pure (post b)))).symm)

/--
@isnad1 id=le.1h6v.s6.73d510050a8f from=translated src=- shape=23c311c2 vocab=fee84753
-/
theorem wp_mono (x : m α) {post post' : α → l} (h : ∀ a, post a ≤ post' a) :
    wp x post ≤ wp x post' := by
  unfold wp
  exact MAlgOrdered.μ_bind_mono
    (f := fun a => pure (post a))
    (g := fun a => pure (post' a))
    (fun a => by simpa [MAlgOrdered.μ_pure] using h a)
    x

/-- `wp` is functorial in the program return value.
@isnad1 id=eq.0h7v.s6.1a7c5dcf26fe from=translated src=- shape=9c32c41b vocab=2f5ef2ce
-/
@[simp]
theorem wp_map [LawfulMonad m] (f : α → β) (x : m α) (post : β → l) :
    wp (f <$> x) post = wp x (fun a => post (f a)) := by
  simpa [Functor.map, bind_pure_comp] using
    (wp_bind (m := m) (l := l) x (fun a => pure (f a)) post)

/-- `wp` preserves applicative sequencing.
@isnad1 id=eq.0h7v.s6.b377fb33cdf0 from=translated src=- shape=4072747b vocab=69a17abd
-/
@[simp]
theorem wp_seq [LawfulMonad m] (f : m (α → β)) (x : m α) (post : β → l) :
    wp (f <*> x) post = wp f (fun g => wp x (fun a => post (g a))) := by
  rw [seq_eq_bind_map, wp_bind]
  congr
  funext g
  simp [wp_map]

/--
@isnad1 id=triple.3h8v.s6.a428d35d5429 from=translated src=- shape=cb5ff740 vocab=3eb8d10b
-/
theorem triple_conseq {pre pre' : l} {x : m α} {post post' : α → l}
    (hpre : pre' ≤ pre) (hpost : ∀ a, post a ≤ post' a) :
    Triple pre x post → Triple pre' x post' := by
  intro h
  exact le_trans hpre (le_trans h (wp_mono x hpost))

/-- Rule for `pure` computations in `Triple`.
@isnad1 id=triple.1h6v.s6.6ba21632bc2b from=translated src=- shape=78c867a1 vocab=ba2cb44e
-/
theorem triple_pure [LawfulMonad m] {pre : l} {x : α} {post : α → l}
    (h : pre ≤ post x) :
    Triple pre (pure x : m α) post := by
  simpa [Triple, wp_pure] using h

/-- Rule for `map` in `Triple`.
@isnad1 id=triple.1h8v.s6.87ea56be175c from=translated src=- shape=c687c0d4 vocab=c67f24cb
-/
theorem triple_map [LawfulMonad m] {pre : l} {x : m α} {f : α → β} {post : β → l}
    (h : Triple pre x (fun a => post (f a))) :
    Triple pre (f <$> x) post := by
  simpa [Triple, wp_map] using h

/-- Monotonicity of `Triple` in its postcondition.
@isnad1 id=triple.2h7v.s6.523db4b1480d from=translated src=- shape=f1a6f2bf vocab=3eb8d10b
-/
theorem triple_mono_post {pre : l} {x : m α} {post post' : α → l}
    (h : Triple pre x post) (hpost : ∀ a, post a ≤ post' a) :
    Triple pre x post' :=
  triple_conseq (m := m) (l := l) (le_rfl : pre ≤ pre) hpost h

/-- Monotonicity of `Triple` in its precondition.
@isnad1 id=triple.2h7v.s6.8ddc7035cbcd from=translated src=- shape=fb49ec02 vocab=3eb8d10b
-/
theorem triple_mono_pre {pre pre' : l} {x : m α} {post : α → l}
    (h : Triple pre x post) (hpre : pre' ≤ pre) :
    Triple pre' x post :=
  triple_conseq (m := m) (l := l) hpre (fun _ => le_rfl) h

/--
@isnad1 id=triple.2h9v.s6.d310cd10bde1 from=translated src=- shape=594fc6e6 vocab=7f3d4955
-/
theorem triple_bind [LawfulMonad m] {pre : l} {x : m α} {cut : α → l}
    {f : α → m β} {post : β → l}
    (hx : Triple pre x cut) (hf : ∀ a, Triple (cut a) (f a) post) :
    Triple pre (x >>= f) post := by
  unfold Triple at *
  rw [wp_bind]
  exact le_trans hx (wp_mono x hf)

end Tengoku.Polyfun.MAlgOrdered

/-! ## Transformer lifting instances

There is deliberately **no globally registered base instance**. The structure map
`μ : m l → l` is a choice of semantics, not something a monad determines: on `FreeM P` it
is a per-operation spec (`PFunctor.OpSpec.toMAlgOrdered` takes the spec and its
monotonicity proof as arguments), and on a monad with exact support it is the demonic or
the angelic reading. Nothing canonical exists to register.

What is registered are the transformer *lifts* below. The intended pattern is to install
the intended base algebra locally at a verification boundary and let the lifts compose
above it; `PolyFunTest/Control/MonadAlgebra.lean` checks that each lift, and stacks of
them, resolve by synthesis over one local base.

The carriers follow the shape of what the transformer adds: `StateT`, `ReaderT`, and
`WriterT` index the lattice by their state, environment, and accumulated log, while
`ExceptT` and `OptionT` keep the base carrier and collapse failure to `⊥`. The collapsing
pair loses the failure branch on purpose; `wpExc` / `wpOpt` below are the honest
two-postcondition alternatives.
-/

namespace Tengoku.Polyfun.MAlgOrdered

variable {m : Type u → Type v} {l : Type u}
variable [Monad m] [LawfulMonad m] [CompleteLattice l] [MAlgOrdered m l]

/-- Lift an ordered monad algebra through `StateT`.-/
@[implicit_reducible] noncomputable def instStateT (σ : Type u) :
    MAlgOrdered (StateT σ m) (σ → l) where
  μ x := fun s => MAlgOrdered.μ (x.run s >>= fun y => pure (y.1 y.2))
  μ_pure x := by
    funext s
    simp [StateT.run_pure, MAlgOrdered.μ_pure]
  μ_bind_mono f g hfg x := by
    intro s
    simp only [StateT.run_bind, bind_assoc]
    exact MAlgOrdered.μ_bind_mono
      (f := fun y => (f y.1).run y.2 >>= fun z => pure (z.1 z.2))
      (g := fun y => (g y.1).run y.2 >>= fun z => pure (z.1 z.2))
      (fun y => (hfg y.1) y.2)
      (x.run s)

attribute [instance] instStateT

/-- Lift an ordered monad algebra through `ReaderT`.-/
@[implicit_reducible] noncomputable def instReaderT (ρ : Type u) :
    MAlgOrdered (ReaderT ρ m) (ρ → l) where
  μ x := fun r => MAlgOrdered.μ (x.run r >>= fun q => pure (q r))
  μ_pure x := by
    funext r
    simp [ReaderT.run_pure, MAlgOrdered.μ_pure]
  μ_bind_mono f g hfg x := by
    intro r
    simp only [ReaderT.run_bind, bind_assoc]
    exact MAlgOrdered.μ_bind_mono
      (f := fun a => (f a).run r >>= fun q => pure (q r))
      (g := fun a => (g a).run r >>= fun q => pure (q r))
      (fun a => (hfg a) r)
      (x.run r)

attribute [instance] instReaderT

/-- Lift an ordered monad algebra through `ExceptT` by interpreting exceptions as `⊥`.-/
@[implicit_reducible] noncomputable def instExceptT (ε : Type u) :
    MAlgOrdered (ExceptT ε m) l where
  μ x := MAlgOrdered.μ <| (fun y : Except ε l =>
    match y with
    | Except.ok z => z
    | Except.error _ => ⊥) <$> x.run
  μ_pure x := by
    simp [MAlgOrdered.μ_pure]
  μ_bind_mono f g hfg x := by
    let collapse : Except ε l → l := fun y =>
      match y with
      | Except.ok z => z
      | Except.error _ => ⊥
    simp only [ExceptT.run_bind, map_bind]
    exact
      (MAlgOrdered.μ_bind_mono
        (f := fun y => collapse <$>
          (match y with
          | Except.ok a => (f a).run
          | Except.error e => pure (Except.error e)))
        (g := fun y => collapse <$>
          (match y with
          | Except.ok a => (g a).run
          | Except.error e => pure (Except.error e)))
        (by
          intro y
          cases y with
          | error e =>
              simp [collapse, MAlgOrdered.μ_pure]
          | ok a =>
              simpa [collapse] using hfg a)
        x.run)

attribute [instance] instExceptT

/-- Lift an ordered monad algebra through `OptionT` by interpreting `none` as `⊥`.-/
@[implicit_reducible] noncomputable def instOptionT :
    MAlgOrdered (OptionT m) l where
  μ x := MAlgOrdered.μ <| (fun y : Option l =>
    match y with
    | some z => z
    | none => ⊥) <$> x.run
  μ_pure x := by
    simp [MAlgOrdered.μ_pure]
  μ_bind_mono f g hfg x := by
    let collapse : Option l → l := fun y =>
      match y with
      | some z => z
      | none => ⊥
    simpa [OptionT.run_bind, Option.elimM, collapse] using
      (MAlgOrdered.μ_bind_mono
        (f := fun y => collapse <$> y.elim (pure none) (fun a => (f a).run))
        (g := fun y => collapse <$> y.elim (pure none) (fun a => (g a).run))
        (by
          intro y
          cases y with
          | none =>
              simp [collapse, MAlgOrdered.μ_pure]
          | some a =>
              simpa [collapse] using hfg a)
        x.run)

attribute [instance] instOptionT

/-- Lift an ordered monad algebra through `WriterT`, threading the accumulated log.

The carrier is `ω → l` for the same reason `StateT`'s is `σ → l`: `bind` multiplies the
prefix's log into the continuation's, so a postcondition that mentions the log has to be
told what has already been written. Taking `ω → l` at the unit recovers the log-oblivious
reading, so nothing is lost by indexing.-/
@[implicit_reducible] noncomputable def instWriterT (ω : Type u) [Monoid ω] :
    MAlgOrdered (WriterT ω m) (ω → l) where
  μ x := fun w => MAlgOrdered.μ (x.run >>= fun p => pure (p.1 (w * p.2)))
  μ_pure x := by
    funext w
    simp [MAlgOrdered.μ_pure]
  μ_bind_mono f g hfg x := by
    intro w
    simp only [WriterT.run_bind, bind_assoc, map_eq_pure_bind, pure_bind]
    exact MAlgOrdered.μ_bind_mono
      (f := fun p => (f p.1).run >>= fun q => pure (q.1 (w * (p.2 * q.2))))
      (g := fun p => (g p.1).run >>= fun q => pure (q.1 (w * (p.2 * q.2))))
      (fun p => by simpa [mul_assoc] using (hfg p.1) (w * p.2))
      x.run

attribute [instance] instWriterT

end Tengoku.Polyfun.MAlgOrdered

/-! ## Honest exception WP

`wpExc` is a derived weakest-precondition combinator for `ExceptT` that records *both*
a success postcondition `postOk : α → l` and a failure postcondition `postErr : ε → l`,
rather than collapsing failures to `⊥`. Symmetrically, `wpOpt` is the analogue for
`OptionT`.

These are derived: they use only the unary algebra `MAlgOrdered m l` of the underlying
monad. The standard `MAlgOrdered (ExceptT ε m)` / `MAlgOrdered (OptionT m)` lifts then
correspond to `wpExc · · (fun _ => ⊥)` and `wpOpt · · ⊥` respectively, which is the
"lossy" case. The honest combinators come with their own `pure`/`throw`/`bind`/
`tryCatch` rules that enable side-by-side reasoning about success and failure paths.
-/

namespace Tengoku.Polyfun.MAlgOrdered

variable {m : Type u → Type v} {l : Type u}
variable [Monad m] [CompleteLattice l] [MAlgOrdered m l]
variable {α β ε : Type u}

/-- Honest weakest precondition for `ExceptT`: takes a success postcondition `postOk`
and a failure postcondition `postErr`, and returns the unary `wp` over the underlying
monad with the postcondition split by case.-/
def wpExc (x : ExceptT ε m α) (postOk : α → l) (postErr : ε → l) : l :=
  MAlgOrdered.wp (m := m) x.run (fun ea =>
    match ea with
    | Except.ok a => postOk a
    | Except.error e => postErr e)

/-- Honest weakest precondition for `OptionT`: takes a `some` postcondition and a
`none` postcondition.-/
def wpOpt (x : OptionT m α) (postSome : α → l) (postNone : l) : l :=
  MAlgOrdered.wp (m := m) x.run (fun oa =>
    match oa with
    | some a => postSome a
    | none => postNone)

variable [LawfulMonad m]

/-- Generic case-split postcondition for `Except`-valued returns, used internally
by `wpExc`.-/
private def excPost (postOk : α → l) (postErr : ε → l) : Except ε α → l := fun ea =>
  match ea with
  | Except.ok a => postOk a
  | Except.error e => postErr e

omit [LawfulMonad m] in
private theorem wpExc_def (x : ExceptT ε m α) (postOk : α → l) (postErr : ε → l) :
    wpExc x postOk postErr = MAlgOrdered.wp (m := m) x.run (excPost postOk postErr) :=
  rfl

/--
@isnad1 id=eq.0h7v.s6.b5307c7d70b9 from=translated src=- shape=626d0883 vocab=3e67db5b
-/
@[simp]
theorem wpExc_pure (a : α) (postOk : α → l) (postErr : ε → l) :
    wpExc (pure a : ExceptT ε m α) postOk postErr = postOk a := by
  rw [wpExc_def, ExceptT.run_pure, wp_pure]
  rfl

/-- `throw e` is `ExceptT.mk (pure (Except.error e))`.
@isnad1 id=eq.0h7v.s6.a21aa9321800 from=translated src=- shape=12b22772 vocab=fb2084f8
-/
@[simp]
theorem wpExc_throw (e : ε) (postOk : α → l) (postErr : ε → l) :
    wpExc (ExceptT.mk (pure (Except.error e)) : ExceptT ε m α) postOk postErr = postErr e := by
  change MAlgOrdered.wp (m := m) (pure (Except.error e)) (excPost postOk postErr) = _
  rw [wp_pure]
  rfl

/-- Bind law for `wpExc`: only the success branch threads through the post-bind
continuation; the failure postcondition is preserved at every step.
@isnad1 id=eq.0h9v.s6.e676b85c8092 from=translated src=- shape=29b0768e vocab=feac9224
-/
theorem wpExc_bind (x : ExceptT ε m α) (f : α → ExceptT ε m β)
    (postOk : β → l) (postErr : ε → l) :
    wpExc (x >>= f) postOk postErr =
      wpExc x (fun a => wpExc (f a) postOk postErr) postErr := by
  rw [wpExc_def, wpExc_def, ExceptT.run_bind, wp_bind]
  congr 1
  funext ea
  cases ea with
  | ok a => rfl
  | error e =>
      rw [wp_pure]
      rfl

/-- Catch law for `wpExc`: `tryCatch x h` exchanges its failure postcondition for the
honest WP of the handler.
@isnad1 id=eq.0h8v.s6.85e077276374 from=translated src=- shape=e04ef0a0 vocab=c8c9336d
-/
theorem wpExc_tryCatch (x : ExceptT ε m α) (h : ε → ExceptT ε m α)
    (postOk : α → l) (postErr : ε → l) :
    wpExc (ExceptT.tryCatch x h) postOk postErr =
      wpExc x postOk (fun e => wpExc (h e) postOk postErr) := by
  unfold wpExc
  unfold ExceptT.tryCatch ExceptT.run ExceptT.mk
  rw [wp_bind]
  congr 1
  funext ea
  cases ea with
  | ok a => rw [wp_pure]
  | error e => rfl

omit [LawfulMonad m] in
/-- `wpExc` is monotone in both postconditions.
@isnad1 id=le.2h9v.s6.146570ac02f9 from=translated src=- shape=47846ad2 vocab=796ad0d0
-/
theorem wpExc_mono (x : ExceptT ε m α)
    {postOk postOk' : α → l} {postErr postErr' : ε → l}
    (hOk : ∀ a, postOk a ≤ postOk' a) (hErr : ∀ e, postErr e ≤ postErr' e) :
    wpExc x postOk postErr ≤ wpExc x postOk' postErr' := by
  rw [wpExc_def, wpExc_def]
  apply wp_mono
  intro ea
  cases ea with
  | ok a => exact hOk a
  | error e => exact hErr e

/-- Generic case-split postcondition for `Option`-valued returns.-/
private def optPost (postSome : α → l) (postNone : l) : Option α → l := fun oa =>
  match oa with
  | some a => postSome a
  | none => postNone

omit [LawfulMonad m] in
private theorem wpOpt_def (x : OptionT m α) (postSome : α → l) (postNone : l) :
    wpOpt x postSome postNone = MAlgOrdered.wp (m := m) x.run (optPost postSome postNone) :=
  rfl

/--
@isnad1 id=eq.0h6v.s5.413bbb2b6373 from=translated src=- shape=789ad79a vocab=53ab60dc
-/
@[simp]
theorem wpOpt_pure (a : α) (postSome : α → l) (postNone : l) :
    wpOpt (pure a : OptionT m α) postSome postNone = postSome a := by
  change MAlgOrdered.wp (m := m) (pure (some a)) (optPost postSome postNone) = _
  rw [wp_pure]
  rfl

/--
@isnad1 id=eq.0h5v.s5.e75c86b193ab from=translated src=- shape=466c69b7 vocab=c0e2dd1e
-/
@[simp]
theorem wpOpt_fail (postSome : α → l) (postNone : l) :
    wpOpt (OptionT.mk (pure none) : OptionT m α) postSome postNone = postNone := by
  change MAlgOrdered.wp (m := m) (pure none) (optPost postSome postNone) = _
  rw [wp_pure]
  rfl

/--
@isnad1 id=eq.0h8v.s6.791b8f99fbb3 from=translated src=- shape=06719b0c vocab=a14a7e8b
-/
theorem wpOpt_bind (x : OptionT m α) (f : α → OptionT m β)
    (postSome : β → l) (postNone : l) :
    wpOpt (x >>= f) postSome postNone =
      wpOpt x (fun a => wpOpt (f a) postSome postNone) postNone := by
  rw [wpOpt_def, wpOpt_def, OptionT.run_bind]
  change MAlgOrdered.wp (m := m) (x.run >>= fun oa =>
      Option.elim oa (pure none) (fun a => (f a).run)) (optPost postSome postNone) = _
  rw [wp_bind]
  congr 1
  funext oa
  cases oa with
  | some a => rfl
  | none =>
      change MAlgOrdered.wp (m := m) (pure none) _ = _
      rw [wp_pure]
      rfl

omit [LawfulMonad m] in
/--
@isnad1 id=le.2h8v.s6.d49c616e5a18 from=translated src=- shape=cdda424b vocab=81acd288
-/
theorem wpOpt_mono (x : OptionT m α)
    {postSome postSome' : α → l} {postNone postNone' : l}
    (hSome : ∀ a, postSome a ≤ postSome' a) (hNone : postNone ≤ postNone') :
    wpOpt x postSome postNone ≤ wpOpt x postSome' postNone' := by
  rw [wpOpt_def, wpOpt_def]
  apply wp_mono
  intro oa
  cases oa with
  | some a => exact hSome a
  | none => exact hNone

end Tengoku.Polyfun.MAlgOrdered
-- Tengoku: root names of this library moved to Tengoku.Polyfun so they do not collide with other libraries (generated)
