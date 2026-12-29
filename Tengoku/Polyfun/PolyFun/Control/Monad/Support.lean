/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import Tengoku.Polyfun.PolyFun.Control.Monad.Algebra
public import Tengoku

/-!
# Exact Monadic Support

Lean core's `MonadAttach` already provides the notion this layer needs: a predicate
`MonadAttach.CanReturn x a`, meaning `a` is a possible return value of `x`, together with
`attach`, which decorates a computation's results with proofs of that predicate.
`LawfulMonadAttach` further pins `CanReturn` down as *the* strongest postcondition. This
file adds the missing half and the `Set`-valued view:

* `ExactMonadAttach` — the *introduction* rules for `CanReturn`. Core proves only
  elimination rules (`canReturn_bind_imp'`, `eq_of_canReturn_pure`, `canReturn_map_imp'`),
  which bound the support from above. Those alone do not pin it down: the monad
  `fun _ => PUnit` with `CanReturn := fun _ _ => False` satisfies `LawfulMonadAttach`
  vacuously, since every core law is an implication *out of* `CanReturn`. Assuming the two
  introduction rules turns each of core's implications into an equivalence, which is what
  support reasoning actually rewrites with.
* `MonadAttach.support x : Set α` — the `Set`-valued view of `CanReturn`, definitionally
  the predicate itself, so `a ∈ support x ↔ CanReturn x a` is `Iff.rfl`.
* The qualitative judgments `AllOutputs` ("always"), `SomeOutput`, and `NoOutput`
  ("never"), with scoped notation `x ⊨ₐ p`, `x ⊨ₛ p`, and `x ⊭ p`.

`ExactMonadAttach` extends `LawfulMonadAttach` rather than the weak class: that excludes
`MonadAttach.trivial` (`CanReturn := fun _ _ => True`, i.e. `support = univ`), while the
introduction rules exclude the empty model. Between them the support is exact.

`AllOutputs` induces the demonic `Prop`-carrier ordered monad algebra `MAlgOrdered m Prop`,
identifying "always" with the trivial-precondition Hoare triple
(`triple_top_iff_allOutputs`); `SomeOutput` gives the angelic companion. Both
algebras are named definitions rather than global instances: transformer
algebras such as `MAlgOrdered.instOptionT` give failures a different meaning,
so a generic global support instance would be incoherent with them.

## Scope

Support is a *value*-level notion here. Core states the limitation directly: `CanReturn`
"neither depends on the prior internal state of the monad, nor does it contain information
about how the state of the monad changes". Concretely, `StateT σ m` and `ReaderT ρ m` do
have `MonadAttach` instances — quantifying existentially over the initial state — and those
supports are canonical, so the elimination theory applies. But `ExactMonadAttach` is *false*
for them: flattened premises may choose unrelated initial indices on the two sides of a
`bind`. For `StateT` this can let the continuation observe a state the prefix did not
produce; for `ReaderT` it can let the two premises use different environments. Reason about
those per run instead, via
`mem_support_stateT_iff` / `mem_support_readerT_iff`; `PolyFunTest` pins the failure with a
counterexample. Oracle- and state-relative supports belong at the specification layer
(`PolyFun.PFunctor.Free.WP`), which indexes the notion by a per-operation answer assignment.

A second limitation is inherited from `MonadAttach`: obtaining an instance requires
producing `attach`, which for continuation-passing monads is impossible to do
non-trivially. CPS encodings such as `PolyFun.Control.Monad.FreeContT` therefore cannot be
`ExactMonadAttach`, matching core's treatment of `StateCpsT` and `ExceptCpsT`.
-/

@[expose] public section
namespace Tengoku.Polyfun end Tengoku.Polyfun open Tengoku.Polyfun 
universe u v w

/-- A monad whose `MonadAttach.CanReturn` predicate is *exact*: besides being the strongest
postcondition (`LawfulMonadAttach`), it is closed under the monad's introduction rules, so
the possible outputs of `pure` and `bind` are exactly what one expects.

Core assumes only the elimination direction of each law, which leaves `CanReturn` free to be
uniformly `False`. These two fields rule that out; together with the `LawfulMonadAttach`
parent — which rules out the uniformly-`True` model — they determine the support exactly.-/
class _root_.Tengoku.Polyfun.ExactMonadAttach (m : Type u → Type v) [Monad m] [MonadAttach m]
    extends LawfulMonadAttach m where
  /-- A pure computation can return its own value.-/
  canReturn_pure {α : Type u} (a : α) : MonadAttach.CanReturn (pure a : m α) a
  /-- Possible outputs compose along `bind`.-/
  canReturn_bind {α β : Type u} {x : m α} {f : α → m β} {a : α} {b : β} :
    MonadAttach.CanReturn x a → MonadAttach.CanReturn (f a) b →
      MonadAttach.CanReturn (x >>= f) b

namespace MonadAttach

variable {m : Type u → Type v} {α β : Type u}

/-- The set of possible outputs of a monadic computation: the `Set`-valued view of
`CanReturn`. Available for any `MonadAttach`; the structural equations are gated behind
`ExactMonadAttach`.-/
def support [MonadAttach m] (x : m α) : Set α :=
  {a | CanReturn x a}

/-- Membership in `support` is `CanReturn`, definitionally.

Stated as a simp lemma because `Set.ofPred` and `Set.Mem` are `implicit_reducible`: `rfl`
and `exact` see through them, but `simp`'s reducible-transparency discharge does not.
@isnad1 id=iff.0h4v.s5.46228529e095 from=translated src=- shape=9b23ae1f vocab=cb65c3ed
-/
@[simp, grind =]
theorem mem_support [MonadAttach m] {x : m α} {a : α} :
    a ∈ support x ↔ CanReturn x a :=
  Iff.rfl

/-! ### Automation contract

Two normal forms, one per layer, chosen so the two do not fight:

* **Membership normalizes to `CanReturn`.** `mem_support` is `@[simp, grind =]`, so
  `a ∈ support x` becomes the atomic reachability predicate, and the per-monad
  `canReturn_iff` lemmas take it the rest of the way to a concrete equation. Those
  lemmas key on `CanReturn`, not on membership, precisely so that they extend the
  chain rather than race `mem_support` for the same left-hand side.
* **Set-level laws produce `support` terms.** `support_pure`, `support_bind`,
  `support_map` are `@[simp]`, so a structural goal is first decomposed at the set
  level and only then unfolded pointwise.

`grind` tags go on the *directed, single-variable* bridges only: membership
unfoldings and the closed-form supports of `pure`/`none`/`error`. The
characterizations that quantify over the support — `support_eq_empty_iff`,
`support_nonempty_iff`, and the `AllOutputs`/`SomeOutput` iffs — stay `@[simp]`-only.
Those are saturation hazards: `grind` case-splits the iff, Skolemizes the support
quantifier into a fresh witness, and the always-tagged `bind` expansions turn that
witness back into more `support` terms with no finite grounding. A proof that needs
one re-supplies it locally, as `grind [allOutputs_iff_forall_support]`.

### Emptiness and branching

These need no exactness: they are about the shape of the `Set`, not about how the
monad's operations act on it. -/

/--
@isnad1 id=eq.0h5v.s5.5282aec2f79a from=translated src=- shape=5eecc79c vocab=3883b203
-/
@[simp]
theorem support_ite [MonadAttach m] (c : Prop) [Decidable c] (x y : m α) :
    support (if c then x else y) = if c then support x else support y := by
  split <;> rfl

/--
@isnad1 id=eq.0h5v.s6.2e5b834c6f73 from=translated src=- shape=b5b83996 vocab=516be2c6
-/
@[simp]
theorem support_dite [MonadAttach m] (c : Prop) [Decidable c] (x : c → m α) (y : ¬ c → m α) :
    support (if h : c then x h else y h) = if h : c then support (x h) else support (y h) := by
  split <;> rfl

section Laws

variable [Monad m] [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]

/--
@isnad1 id=eq.0h3v.s5.679caad4328e from=translated src=- shape=36f38ed5 vocab=887fd36f
-/
@[simp]
theorem support_pure (b : α) : support (pure b : m α) = {b} := by
  ext c
  refine ⟨fun h => (LawfulMonadAttach.eq_of_canReturn_pure h).symm, fun h => ?_⟩
  rw [Set.mem_singleton_iff] at h
  subst h
  exact ExactMonadAttach.canReturn_pure c

/--
@isnad1 id=eq.0h5v.s6.2e0f62a1c9bd from=translated src=- shape=bfee49ef vocab=80dbf6a3
-/
@[simp]
theorem support_bind (x : m α) (f : α → m β) :
    support (x >>= f) = ⋃ a ∈ support x, support (f a) := by
  ext b
  simp only [Set.mem_iUnion]
  refine ⟨fun h => ?_, fun ⟨a, ha, hb⟩ => ExactMonadAttach.canReturn_bind ha hb⟩
  obtain ⟨a, ha, hb⟩ := LawfulMonadAttach.canReturn_bind_imp' h
  exact ⟨a, ha, hb⟩

/-! #### The structural laws on `CanReturn`

The same three equations keyed on the reachability predicate rather than on set
membership. `support_pure`/`support_bind`/`support_map` decompose a goal at the set
level; these finish it pointwise, and they are what makes `CanReturn` a usable normal
form rather than a dead end. Core supplies only the elimination halves
(`eq_of_canReturn_pure`, `canReturn_bind_imp'`, `canReturn_map_imp'`); the
introduction halves are exactly `ExactMonadAttach`'s two fields, so the equivalences
need both classes.

Their orientation matches the corresponding `mem_support_*` lemmas, so the two routes
through the simp set — unfold membership first, or rewrite the set first — converge on
the same normal form instead of racing. -/

/--
@isnad1 id=iff.0h4v.s5.7de90e9405f4 from=translated src=- shape=ea347257 vocab=fdaf5d4d
-/
@[simp, grind =]
theorem canReturn_pure_iff {a b : α} : CanReturn (pure b : m α) a ↔ a = b :=
  ⟨fun h => (LawfulMonadAttach.eq_of_canReturn_pure h).symm,
    fun h => by subst h; exact ExactMonadAttach.canReturn_pure _⟩

/--
@isnad1 id=iff.0h6v.s6.505377f0a307 from=translated src=- shape=f3e48a66 vocab=3e4a8ee0
-/
@[local simp, grind =]
theorem canReturn_bind_iff {x : m α} {f : α → m β} {b : β} :
    CanReturn (x >>= f) b ↔ ∃ a, CanReturn x a ∧ CanReturn (f a) b :=
  ⟨LawfulMonadAttach.canReturn_bind_imp',
    fun ⟨_, ha, hb⟩ => ExactMonadAttach.canReturn_bind ha hb⟩

/--
@isnad1 id=iff.0h6v.s6.5c0982a3fa86 from=translated src=- shape=982312e1 vocab=7e865107
-/
@[local simp, grind =]
theorem canReturn_map_iff {g : α → β} {x : m α} {b : β} :
    CanReturn (g <$> x) b ↔ ∃ a, CanReturn x a ∧ g a = b :=
  ⟨LawfulMonadAttach.canReturn_map_imp',
    fun ⟨a, ha, hab⟩ => hab ▸ by
      rw [← bind_pure_comp]
      exact ExactMonadAttach.canReturn_bind ha (ExactMonadAttach.canReturn_pure _)⟩

/--
@isnad1 id=iff.0h6v.s6.dc7ae5c5f85a from=translated src=- shape=3b41a5ca vocab=6b17ba30
-/
theorem mem_support_bind {x : m α} {f : α → m β} {b : β} :
    b ∈ support (x >>= f) ↔ ∃ a ∈ support x, b ∈ support (f a) := by
  simp

/--
@isnad1 id=eq.0h5v.s5.e3f7dbfaf794 from=translated src=- shape=36f94d06 vocab=3fbc5aaf
-/
@[local simp]
theorem support_map (g : α → β) (x : m α) : support (g <$> x) = g '' support x := by
  rw [← bind_pure_comp, support_bind]
  ext b
  simp [eq_comm]

/--
@isnad1 id=eq.0h5v.s6.8073683b4675 from=translated src=- shape=f9fe3291 vocab=19c697b4
-/
@[simp]
theorem support_seq (f : m (α → β)) (x : m α) :
    support (f <*> x) = ⋃ g ∈ support f, g '' support x := by
  rw [seq_eq_bind_map, support_bind]
  simp only [support_map]

end Laws
attribute [local simp] MonadAttach.canReturn_bind_iff MonadAttach.canReturn_map_iff MonadAttach.canReturn_pure_iff

/-! ## Always / some / never output judgments -/

/-- Every possible output of `x` satisfies `p` — the "always true" judgment.

Stated over `CanReturn` rather than as a bounded quantifier over `support`, because the
modality does not need to expose a `Set` in its interface. This makes the same shape easy
to index when a flattened set of values is too coarse, as for `StateT`; the indexed
carrier there is still the honest set of value/final-state pairs. The two unindexed
spellings are definitionally interchangeable — `allOutputs_iff_forall_support` and
`allOutputs_iff_forall_canReturn` are both `Iff.rfl` — so nothing downstream has to choose.-/
def AllOutputs [MonadAttach m] (p : α → Prop) (x : m α) : Prop :=
  ∀ a, CanReturn x a → p a

/-- Some possible output of `x` satisfies `p`. The angelic half of the pair; see
`AllOutputs` for why it is stated over `CanReturn`.-/
def SomeOutput [MonadAttach m] (p : α → Prop) (x : m α) : Prop :=
  ∃ a, CanReturn x a ∧ p a

/-- No possible output of `x` satisfies `p` — the "never true" judgment.-/
def NoOutput [MonadAttach m] (p : α → Prop) (x : m α) : Prop :=
  AllOutputs (fun a => ¬ p a) x

@[inherit_doc AllOutputs]
scoped notation:50 x:51 " ⊨ₐ " p:51 => MonadAttach.AllOutputs p x

@[inherit_doc SomeOutput]
scoped notation:50 x:51 " ⊨ₛ " p:51 => MonadAttach.SomeOutput p x

@[inherit_doc NoOutput]
scoped notation:50 x:51 " ⊭ " p:51 => MonadAttach.NoOutput p x

section Judgments

variable [MonadAttach m]

/--
@isnad1 id=iff.0h4v.s5.0275662b6327 from=translated src=- shape=b9ecd728 vocab=0817664b
-/
theorem allOutputs_iff_forall_support (p : α → Prop) (x : m α) :
    AllOutputs p x ↔ ∀ a ∈ support x, p a :=
  Iff.rfl

/--
@isnad1 id=iff.0h4v.s5.2bd6b55901e4 from=translated src=- shape=2843cfe3 vocab=0a7fd841
-/
theorem allOutputs_iff_forall_canReturn (p : α → Prop) (x : m α) :
    AllOutputs p x ↔ ∀ a, CanReturn x a → p a :=
  Iff.rfl

/--
@isnad1 id=iff.0h5v.s5.83fcd2bdd4ad from=translated src=- shape=c159f114 vocab=b2ccf579
-/
theorem allOutputs_and (p q : α → Prop) (x : m α) :
    AllOutputs (fun a => p a ∧ q a) x ↔ AllOutputs p x ∧ AllOutputs q x :=
  ⟨fun h => ⟨fun a ha => (h a ha).1, fun a ha => (h a ha).2⟩,
    fun ⟨hp, hq⟩ a ha => ⟨hp a ha, hq a ha⟩⟩

/-! #### Negation

Classically, the pair is dual: the demonic judgment is the negation of the angelic one
at the negated predicate, and conversely. Only one direction was available before. -/

/-! #### Disjunction, conjunction, and monotonicity in the computation

`allOutputs_and` was already available; these complete the square. Note the
directions: the demonic judgment distributes over `∧` and only absorbs `∨`, and the
angelic one is the mirror image. -/

/--
@isnad1 id=alloutpu.0h3v.s4.8ffeda4d727f from=translated src=- shape=aace035f vocab=b2ccf579
-/
@[simp]
theorem allOutputs_true (x : m α) : AllOutputs (fun _ => True) x :=
  fun _ _ => trivial

/--
@isnad1 id=iff.0h3v.s4.143ee573366e from=translated src=- shape=523258a6 vocab=caeb3908
-/
@[simp]
theorem someOutput_false_iff (x : m α) : SomeOutput (fun _ => False) x ↔ False := by
  simp [SomeOutput]

end Judgments

section JudgmentLaws

variable [Monad m] [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]

/--
@isnad1 id=iff.0h4v.s5.17846db6044f from=translated src=- shape=c3493cb0 vocab=7d16d39f
-/
@[simp]
theorem allOutputs_pure (p : α → Prop) (a : α) :
    AllOutputs p (pure a : m α) ↔ p a := by
  simp [AllOutputs]

/--
@isnad1 id=iff.0h6v.s6.fb81c8f518ec from=translated src=- shape=0a60537e vocab=052db0c2
-/
@[simp]
theorem allOutputs_bind (p : β → Prop) (x : m α) (f : α → m β) :
    AllOutputs p (x >>= f) ↔ ∀ a ∈ support x, AllOutputs p (f a) := by
  constructor
  · intro h a ha b hb
    exact h b (mem_support_bind.mpr ⟨a, ha, hb⟩)
  · intro h b hb
    obtain ⟨a, ha, hb⟩ := mem_support_bind.mp hb
    exact h a ha b hb

/--
@isnad1 id=iff.0h4v.s5.810fd5738afb from=translated src=- shape=c3493cb0 vocab=f429dc57
-/
@[simp]
theorem someOutput_pure (p : α → Prop) (a : α) :
    SomeOutput p (pure a : m α) ↔ p a := by
  simp [SomeOutput]

/--
@isnad1 id=iff.0h6v.s6.fc3ba4599d29 from=translated src=- shape=78a9047b vocab=d38bd237
-/
@[simp]
theorem someOutput_bind (p : β → Prop) (x : m α) (f : α → m β) :
    SomeOutput p (x >>= f) ↔ ∃ a ∈ support x, SomeOutput p (f a) := by
  constructor
  · rintro ⟨b, hb, hp⟩
    obtain ⟨a, ha, hb⟩ := mem_support_bind.mp hb
    exact ⟨a, ha, b, hb, hp⟩
  · rintro ⟨a, ha, b, hb, hp⟩
    exact ⟨b, mem_support_bind.mpr ⟨a, ha, hb⟩, hp⟩

/--
@isnad1 id=iff.0h4v.s5.55a85a79ea39 from=translated src=- shape=09f54982 vocab=bee078c5
-/
@[simp]
theorem noOutput_pure (p : α → Prop) (a : α) :
    NoOutput p (pure a : m α) ↔ ¬ p a := by
  simp [NoOutput]

/--
@isnad1 id=iff.0h6v.s6.295269da965a from=translated src=- shape=0a60537e vocab=2613fc80
-/
@[simp]
theorem noOutput_bind (p : β → Prop) (x : m α) (f : α → m β) :
    NoOutput p (x >>= f) ↔ ∀ a ∈ support x, NoOutput p (f a) := by
  simp [NoOutput]

end JudgmentLaws

/-! ## Induced ordered monad algebras on `Prop`

`AllOutputs` is the demonic `Prop`-carrier ordered monad algebra: its induced
`MAlgOrdered.wp` is the support-based weakest precondition, and the trivial-precondition
triple is exactly the "always" judgment. The angelic companion built from `SomeOutput` is
provided as a plain definition rather than an instance, since the two share an instance
head. -/

section PropAlgebra

variable {m : Type → Type v} [Monad m] [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]
variable {α : Type}

/-- The demonic `Prop`-carrier ordered monad algebra of a monad with exact support:
`μ` asserts that every possible output is a true proposition. This is deliberately
not a global instance: for example, the existing `OptionT` algebra interprets
`none` as `⊥`, whereas exact-support partial correctness interprets its empty
support vacuously. Install this definition locally when support semantics is
intended.-/
@[instance_reducible]
def mAlgOrderedPropDemonic : MAlgOrdered m Prop where
  μ x := AllOutputs id x
  μ_pure x := propext (allOutputs_pure id x)
  μ_bind_mono f g hfg x := by
    simp only [allOutputs_bind]
    exact fun h a ha => hfg a (h a ha)

attribute [local instance] mAlgOrderedPropDemonic

/-- The angelic `Prop`-carrier ordered monad algebra: `μ` asserts that some possible output
is a true proposition. Not an instance — it shares an instance head with the demonic
`mAlgOrderedPropDemonic`.-/
@[instance_reducible]
def mAlgOrderedPropAngelic : MAlgOrdered m Prop where
  μ x := SomeOutput id x
  μ_pure x := propext (someOutput_pure id x)
  μ_bind_mono f g hfg x := by
    simp only [someOutput_bind]
    exact fun ⟨a, ha, h⟩ => ⟨a, ha, hfg a h⟩

section Angelic

attribute [local instance] mAlgOrderedPropAngelic

end Angelic

end PropAlgebra

/-! ## Recovering the `MonadLiftT` presentation

`MonadAttach` is the canonical interface for reachability here: it is core's, it carries
a lawfulness hierarchy, and core supplies instances for the transformers this library
cares about. The `MonadLiftT m SetM` spelling below is a **compatibility shim for a
downstream still phrased that way**, not the recommended API — register it locally when
migrating, rather than building against it.

Two things this does *not* say. `SetM` remains perfectly good as a **carrier**:
`support : Set α` is unchanged, and `PFunctor.FreeM.support_eq_liftM_univ` — which
genuinely folds into `SetM` as a monad — stays. What is being demoted is the lift as an
*interface*. And unlike the probability layer's `PMF` retirement, there is no upstream
force here: `SetM` is not being deprecated by Mathlib. This is a project standardizing
on core's vocabulary, nothing more.

One concrete argument for the direction, which is otherwise recorded nowhere:
`support_eq_liftM_univ` is restricted to `{γ : Type uB}`, because `FreeM.liftM` pins the
payload universe to the *direction* universe. `MonadAttach.support` on `FreeM P` carries
no such restriction. The attach-based presentation is strictly more universe-polymorphic
than the fold.

The two declarations are deliberately not instances, so that support reasoning does not
perturb monad-lift instance search. -/

/-- The support map as a monad lift into `SetM`. Not an instance.-/
@[instance_reducible]
def toMonadLiftT (m : Type u → Type v) [MonadAttach m] :
    MonadLiftT m SetM where
  monadLift x := (support x : SetM _)

/-! ## Transport along a monad lift

Core proves the elimination half — lifting cannot *create* possible outputs — so a
lift can only shrink the support, and a demonic obligation therefore transfers along
it for free.

The introduction half is **not** available generically, and cannot be: nothing in
`MonadLiftT` or its lawfulness class says the lift preserves reachability, and a lift
into a monad whose `CanReturn` is uniformly `False` satisfies every law while losing
every output. A caller that needs `support (liftM x) = support x` must supply that
equation for its particular lift; `FreeM`'s powerset fold
(`PFunctor.FreeM.support_eq_liftM_univ`) is the worked instance. -/

section Transport

variable {m : Type u → Type v} {n : Type u → Type w} {α : Type u}
variable [Monad m] [LawfulMonad m] [MonadAttach m] [LawfulMonadAttach m]
variable [Monad n] [LawfulMonad n] [MonadAttach n] [LawfulMonadAttach n]
variable [MonadLiftT m n] [LawfulMonadLiftT m n]

end Transport

/-! ## Base instances

Core supplies `MonadAttach` and `LawfulMonadAttach` for `Id`, `Option`, `OptionT`,
`ExceptT`, `StateT`, and `ReaderT`; only the exactness fields are needed here. `Except` and
`SetM` have no core instance and are supplied below. -/

section Instances

/-- Core provides no `MonadAttach (Except ε)` at this pin, only the transformer version; this
mirrors core's `Option` instance. An identical declaration has landed upstream and ships in
Lean v4.35, so delete this instance and the one below it at that toolchain bump.-/
local instance instMonadAttachExcept {ε : Type u} : MonadAttach (Except ε) where
  CanReturn x a := x = Except.ok a
  attach
    | .ok a => .ok ⟨a, rfl⟩
    | .error e => .error e

/-- Core's `MonadAttach (ExceptT ε m)` is stated at `max`-joined universes, which blocks
synthesis in a universe-polymorphic context; this alias instantiates it at a single
universe. Delete once the upstream declaration is repaired.-/
local instance instMonadAttachExceptT {ε : Type u} {m : Type u → Type v} [Monad m]
    [MonadAttach m] : MonadAttach (ExceptT ε m) :=
  instMonadAttachExceptTOfMonad.{u, u, v}

/-- The powerset monad is its own support.-/
instance instMonadAttachSetM : MonadAttach SetM where
  CanReturn s a := a ∈ SetM.run s
  attach _ := (Set.univ : Set _)

variable {m : Type u → Type v} [Monad m] [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]

/-! ### Per-monad unfoldings

Each base monad's `CanReturn` is a concrete predicate, so membership in its support
has a concrete spelling. Every one of these is `Iff.rfl`; naming them keeps callers
from reaching through `support` and `CanReturn` with `change`. -/

section Unfoldings

variable {α : Type u}

/--
@isnad1 id=iff.0h3v.s4.bdfb61dd37b0 from=translated src=- shape=440417ee vocab=aa86d3ef
-/
@[simp, grind =]
theorem Id.canReturn_iff {x : Id α} {a : α} : CanReturn x a ↔ x.run = a :=
  Iff.rfl

/--
@isnad1 id=eq.0h2v.s4.32e7c3f7584e from=translated src=- shape=ab85a206 vocab=18761b31
-/
@[local simp]
theorem Id.support_eq_singleton (x : Id α) : support x = {x.run} := by
  ext a
  rw [mem_support, Id.canReturn_iff, Set.mem_singleton_iff]
  exact eq_comm

/--
@isnad1 id=iff.0h3v.s4.cc0141312123 from=translated src=- shape=974f2a16 vocab=c0b6c0bf
-/
@[simp, grind =]
theorem Option.canReturn_iff {x : Option α} {a : α} : CanReturn x a ↔ x = some a :=
  Iff.rfl

/--
@isnad1 id=eq.0h2v.s4.8e5bd488ec8c from=translated src=- shape=9dcdae1d vocab=4b8b7599
-/
@[local simp, grind =]
theorem Option.support_some (a : α) : support (some a) = {a} := by
  ext b
  rw [mem_support, Option.canReturn_iff, Set.mem_singleton_iff]
  exact ⟨fun h => (Option.some.inj h).symm, fun h => by rw [h]⟩

/--
@isnad1 id=eq.0h1v.s4.32ad95fc0bee from=translated src=- shape=86fbe088 vocab=c278abbf
-/
@[simp, grind =]
theorem Option.support_none : support (none : Option α) = ∅ := by
  ext b
  rw [mem_support, Option.canReturn_iff]
  simp

/--
@isnad1 id=iff.0h4v.s4.f5c999c17ae1 from=translated src=- shape=7cc928b4 vocab=aa29df3f
-/
@[simp, grind =]
theorem Except.canReturn_iff {ε : Type u} {x : Except ε α} {a : α} :
    CanReturn x a ↔ x = Except.ok a :=
  Iff.rfl

/--
@isnad1 id=eq.0h3v.s4.3941b96c534f from=translated src=- shape=13c6e886 vocab=2cd2665e
-/
@[simp, grind =]
theorem Except.support_ok {ε : Type u} (a : α) : support (Except.ok a : Except ε α) = {a} := by
  ext b
  rw [mem_support, Except.canReturn_iff, Set.mem_singleton_iff]
  exact ⟨fun h => (Except.ok.inj h).symm, fun h => by rw [h]⟩

/--
@isnad1 id=eq.0h3v.s4.227f66aeebf9 from=translated src=- shape=f4021c05 vocab=ffb105cb
-/
@[simp, grind =]
theorem Except.support_error {ε : Type u} (e : ε) :
    support (Except.error e : Except ε α) = ∅ := by
  ext b
  rw [mem_support, Except.canReturn_iff]
  simp

/--
@isnad1 id=iff.0h3v.s4.3c4977534af6 from=translated src=- shape=33e4c789 vocab=3bc1ab19
-/
@[simp, grind =]
theorem SetM.canReturn_iff {x : SetM α} {a : α} : CanReturn x a ↔ a ∈ SetM.run x :=
  Iff.rfl

/--
@isnad1 id=eq.0h2v.s4.9af548940669 from=translated src=- shape=897a6c68 vocab=d6d873e1
-/
@[simp]
theorem SetM.support_eq_run (x : SetM α) : support x = SetM.run x :=
  Set.ext fun _ => Iff.rfl

variable {m : Type u → Type v} [Monad m] [MonadAttach m]

/--
@isnad1 id=iff.0h4v.s5.9d75535ee449 from=translated src=- shape=26bde155 vocab=49b65ad9
-/
@[simp, grind =]
theorem OptionT.canReturn_iff {x : OptionT m α} {a : α} :
    CanReturn x a ↔ some a ∈ support x.run :=
  Iff.rfl

/--
@isnad1 id=iff.0h5v.s5.71111705dad6 from=translated src=- shape=60d2f541 vocab=3952adb0
-/
@[local simp, grind =]
theorem ExceptT.canReturn_iff {ε : Type u} {x : ExceptT ε m α} {a : α} :
    CanReturn x a ↔ Except.ok a ∈ support x.run :=
  Iff.rfl

end Unfoldings
attribute [local simp] MonadAttach.Id.canReturn_iff MonadAttach.Option.canReturn_iff MonadAttach.OptionT.canReturn_iff

/-! ### The writer transformer

`WriterT ω m` accumulates an output alongside the value, so the honest reading of its
support is the one that keeps that output: a value is possible exactly when it is
returned *together with some accumulator*. This is the same rule the measure semantics
uses for the same transformer — a writer computation denotes the underlying `m (α × ω)`
rather than discarding `ω` — and unlike `StateT` it costs nothing, because there is no
*input* index to choose. Both introduction rules survive: `pure` writes the unit, and
two composable outputs compose with their accumulators multiplied. -/

section WriterT

variable {ω : Type u} [Monoid ω]

instance instMonadAttachWriterT : MonadAttach (WriterT ω m) where
  CanReturn x a := ∃ w, CanReturn x.run (a, w)
  attach x := WriterT.mk <|
    (fun p => (⟨p.1.1, ⟨p.1.2, p.2⟩⟩, p.1.2)) <$> MonadAttach.attach x.run

end WriterT

/-! ### Stateful monads

`StateT` and `ReaderT` do have core `MonadAttach` instances, existentially quantified over
the initial state or environment, and those supports are canonical. They are *not*
`ExactMonadAttach`: possible outputs do not compose along `bind`, because its flattened
premises may be witnessed at different initial indices. Reason per run instead. -/

/-! #### Indexed support

The flattened support above is canonical but coarse: it quantifies the initial state
existentially, and independently on each side of a `bind`, which is exactly why
`ExactMonadAttach` fails. Indexing repairs that. `supportFrom s x` is the set of
result/final-state pairs reachable *from `s`*, and its bind law is exact — the
continuation is only ever run from states the prefix actually produced — needing no
exactness on the transformer, because nothing is flattened away.

This is the same move the probabilistic semantics makes for the same transformer:
state-indexed computations denote a `Kernel σ (α × σ)` rather than a measure, because
there is no canonical initial state to integrate over. Kernels are to measures as
indexed support is to support. -/

/-- The result/final-state pairs reachable by running `x` from the initial state `s`.-/
def StateT.supportFrom {σ : Type u} (s : σ) (x : StateT σ m α) : Set (α × σ) :=
  support (x.run s)

/-- The outputs reachable by running `x` in the environment `r`.-/
def ReaderT.supportAt {ρ : Type u} (r : ρ) (x : ReaderT ρ m α) : Set α :=
  support (x.run r)

/--
@isnad1 id=eq.0h5v.s6.dd72b9dc60e9 from=translated src=- shape=21c9d5ae vocab=91fe789e
-/
@[simp, grind =]
theorem StateT.supportFrom_pure {σ : Type u} (s : σ) (a : α) :
    StateT.supportFrom s (pure a : StateT σ m α) = {(a, s)} := by
  rw [StateT.supportFrom, StateT.run_pure, support_pure]

/--
@isnad1 id=eq.0h5v.s5.3dd56f9e1873 from=translated src=- shape=6f2fd5c4 vocab=9e570c5b
-/
@[simp, grind =]
theorem ReaderT.supportAt_pure {ρ : Type u} (r : ρ) (a : α) :
    ReaderT.supportAt r (pure a : ReaderT ρ m α) = {a} := by
  rw [ReaderT.supportAt, ReaderT.run_pure, support_pure]

/-- **The exact bind law.** Unlike the flattened `support`, this composes: the
continuation is run only from states the prefix actually produces, so no witness is
chosen independently on the two sides. Needs only `[ExactMonadAttach m]` on the base
monad — `StateT σ m` itself is deliberately not `ExactMonadAttach`, and does not need
to be.
@isnad1 id=eq.0h7v.s7.9d36ebb461e3 from=translated src=- shape=835d0fda vocab=b4ac11cb
-/
@[simp]
theorem StateT.supportFrom_bind {σ : Type u} (s : σ) (x : StateT σ m α)
    (f : α → StateT σ m β) :
    StateT.supportFrom s (x >>= f)
      = ⋃ p ∈ StateT.supportFrom s x, StateT.supportFrom p.2 (f p.1) := by
  rw [StateT.supportFrom, StateT.run_bind, support_bind]
  rfl

/-- The environment version, where the same `r` is threaded to both sides.
@isnad1 id=eq.0h7v.s6.515ac5469030 from=translated src=- shape=52664224 vocab=eb712c53
-/
@[simp]
theorem ReaderT.supportAt_bind {ρ : Type u} (r : ρ) (x : ReaderT ρ m α)
    (f : α → ReaderT ρ m β) :
    ReaderT.supportAt r (x >>= f)
      = ⋃ a ∈ ReaderT.supportAt r x, ReaderT.supportAt r (f a) := by
  rw [ReaderT.supportAt, ReaderT.run_bind, support_bind]
  rfl

/--
@isnad1 id=eq.0h7v.s6.c30dca962a12 from=translated src=- shape=048a8a66 vocab=d4e2f79a
-/
@[simp]
theorem StateT.supportFrom_map {σ : Type u} (s : σ) (g : α → β) (x : StateT σ m α) :
    StateT.supportFrom s (g <$> x)
      = (fun p => (g p.1, p.2)) '' StateT.supportFrom s x := by
  rw [StateT.supportFrom, StateT.run_map, support_map]
  rfl

/--
@isnad1 id=eq.0h7v.s6.33c3f59deda7 from=translated src=- shape=48a08c9b vocab=69c0474f
-/
@[simp]
theorem ReaderT.supportAt_map {ρ : Type u} (r : ρ) (g : α → β) (x : ReaderT ρ m α) :
    ReaderT.supportAt r (g <$> x) = g '' ReaderT.supportAt r x := by
  rw [ReaderT.supportAt, ReaderT.run_map, support_map]
  rfl

/-! #### Indexed judgments

The modal pair, indexed. These are the primary indexed notions and `supportFrom` is
their equality instance, exactly as `support` is `SomeOutput`'s in the unindexed case
(`support_eq_setOf_someOutput`). The state-indexed predicate ranges over the *pair*: a
`StateT` computation's outcome is a value together with a final state, and forgetting
the state is what makes the flattened judgments fail to compose. -/

/-- Every outcome reachable from `s` satisfies `p`.-/
def StateT.AllOutputsFrom {σ : Type u} (s : σ) (p : α → σ → Prop) (x : StateT σ m α) : Prop :=
  ∀ q ∈ StateT.supportFrom s x, p q.1 q.2

/-- Some outcome reachable from `s` satisfies `p`.-/
def StateT.SomeOutputFrom {σ : Type u} (s : σ) (p : α → σ → Prop) (x : StateT σ m α) : Prop :=
  ∃ q ∈ StateT.supportFrom s x, p q.1 q.2

/-- No outcome reachable from `s` satisfies `p`.-/
def StateT.NoOutputFrom {σ : Type u} (s : σ) (p : α → σ → Prop) (x : StateT σ m α) : Prop :=
  StateT.AllOutputsFrom s (fun a s' => ¬ p a s') x

@[inherit_doc StateT.AllOutputsFrom]
scoped notation:50 x:51 " ⊨ₐ[" s "] " p:51 => MonadAttach.StateT.AllOutputsFrom s p x

@[inherit_doc StateT.SomeOutputFrom]
scoped notation:50 x:51 " ⊨ₛ[" s "] " p:51 => MonadAttach.StateT.SomeOutputFrom s p x

@[inherit_doc StateT.NoOutputFrom]
scoped notation:50 x:51 " ⊭[" s "] " p:51 => MonadAttach.StateT.NoOutputFrom s p x

/--
@isnad1 id=iff.0h6v.s5.f69c7094bb33 from=translated src=- shape=668fb06a vocab=25f7102d
-/
@[simp]
theorem StateT.allOutputsFrom_pure {σ : Type u} (s : σ) (p : α → σ → Prop) (a : α) :
    StateT.AllOutputsFrom s p (pure a : StateT σ m α) ↔ p a s := by
  simp [StateT.AllOutputsFrom]

/--
@isnad1 id=iff.0h6v.s5.5503a815af7b from=translated src=- shape=668fb06a vocab=506bfc58
-/
@[simp]
theorem StateT.someOutputFrom_pure {σ : Type u} (s : σ) (p : α → σ → Prop) (a : α) :
    StateT.SomeOutputFrom s p (pure a : StateT σ m α) ↔ p a s := by
  simp [StateT.SomeOutputFrom]

/-- The indexed demonic bind rule. This is the judgment-level form of
`StateT.supportFrom_bind`, and like it needs no exactness on the transformer.
@isnad1 id=iff.0h8v.s6.9b2419888945 from=translated src=- shape=e6665498 vocab=c6a3c878
-/
@[simp]
theorem StateT.allOutputsFrom_bind {σ : Type u} (s : σ) (p : β → σ → Prop)
    (x : StateT σ m α) (f : α → StateT σ m β) :
    StateT.AllOutputsFrom s p (x >>= f)
      ↔ ∀ q ∈ StateT.supportFrom s x, StateT.AllOutputsFrom q.2 p (f q.1) := by
  constructor
  · intro h q hq a ha
    exact h a (by rw [StateT.supportFrom_bind]; exact Set.mem_biUnion hq ha)
  · intro h a ha
    rw [StateT.supportFrom_bind] at ha
    obtain ⟨q, hq, ha'⟩ := Set.mem_iUnion₂.mp ha
    exact h q hq a ha'

/-- The indexed angelic bind rule.
@isnad1 id=iff.0h8v.s6.03f88262dc77 from=translated src=- shape=7a585ce9 vocab=99e1985a
-/
@[simp]
theorem StateT.someOutputFrom_bind {σ : Type u} (s : σ) (p : β → σ → Prop)
    (x : StateT σ m α) (f : α → StateT σ m β) :
    StateT.SomeOutputFrom s p (x >>= f)
      ↔ ∃ q ∈ StateT.supportFrom s x, StateT.SomeOutputFrom q.2 p (f q.1) := by
  simp only [StateT.SomeOutputFrom, StateT.supportFrom_bind, Set.mem_iUnion, exists_prop]
  tauto

end Instances
attribute [local instance] MonadAttach.instMonadAttachExcept MonadAttach.instMonadAttachExceptT
attribute [local simp] MonadAttach.Id.canReturn_iff MonadAttach.Option.canReturn_iff MonadAttach.OptionT.canReturn_iff

end MonadAttach
-- Tengoku: 8 registration(s) of this module made local so they do not change other libraries (generated)
-- Tengoku: root names of this library moved to Tengoku.Polyfun so they do not collide with other libraries (generated)
