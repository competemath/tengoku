/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import Tengoku.Polyfun.PolyFun.Control.Monad.Algebra.Relational
public import Tengoku.Polyfun.PolyFun.Control.Monad.Support

/-!
# Relational weakest preconditions from exact support

This file supplies two concrete `Prop`-valued relational monad algebras for monads with
exact support:

* the **demonic** algebra requires the postcondition for every pair of possible outputs;
* the **angelic** algebra requires it for some pair of possible outputs.

Both observations satisfy strict bind and are anchored to their matching unary support
algebras. The definitions are deliberately named rather than global instances because
the demonic and angelic interpretations have the same instance head, and because other
relational semantics (for example couplings) may be appropriate for the same monads.
-/

@[expose] public section
attribute [local instance] MonadAttach.instMonadAttachExcept MonadAttach.instMonadAttachExceptT MonadAttach.instMonadAttachSetM MonadAttach.instMonadAttachWriterT
attribute [local simp] MonadAttach.Id.canReturn_iff MonadAttach.Option.canReturn_iff MonadAttach.OptionT.canReturn_iff MonadAttach.canReturn_bind_iff MonadAttach.canReturn_map_iff MonadAttach.canReturn_pure_iff

namespace Tengoku.Polyfun end Tengoku.Polyfun open Tengoku.Polyfun 
universe v₁ v₂

namespace MonadAttach

open Tengoku.Polyfun.MAlgRelOrdered

variable {m₁ : Type → Type v₁} {m₂ : Type → Type v₂}
variable [Monad m₁] [Monad m₂] [LawfulMonad m₁] [LawfulMonad m₂]
variable [MonadAttach m₁] [MonadAttach m₂] [ExactMonadAttach m₁] [ExactMonadAttach m₂]

/-- The demonic relational support algebra: every possible left output and every possible
right output must satisfy the relational postcondition.-/
@[instance_reducible]
def mAlgRelOrderedPropDemonic : MAlgRelOrdered m₁ m₂ Prop where
  rwp x y post := AllOutputs (fun a => AllOutputs (post a) y) x
  rwp_pure _ _ _ := by simp
  rwp_mono hpost := by
    intro h a ha b hb
    exact hpost a b (h a ha b hb)
  rwp_bind_le x y f g post := by
    intro h c hc d hd
    obtain ⟨a, ha, hc⟩ := mem_support_bind.mp hc
    obtain ⟨b, hb, hd⟩ := mem_support_bind.mp hd
    exact h a ha b hb c hc d hd

/-- The angelic relational support algebra: some possible left/right output pair must
satisfy the relational postcondition.-/
@[instance_reducible]
def mAlgRelOrderedPropAngelic : MAlgRelOrdered m₁ m₂ Prop where
  rwp x y post := SomeOutput (fun a => SomeOutput (post a) y) x
  rwp_pure _ _ _ := by simp
  rwp_mono hpost := by
    rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨a, ha, b, hb, hpost a b hab⟩
  rwp_bind_le x y f g post := by
    rintro ⟨a, ha, b, hb, c, hc, d, hd, hcd⟩
    exact ⟨c, mem_support_bind.mpr ⟨a, ha, hc⟩,
      d, mem_support_bind.mpr ⟨b, hb, hd⟩, hcd⟩

section Demonic

attribute [local instance] mAlgRelOrderedPropDemonic mAlgOrderedPropDemonic

/-- Support characterization of the demonic relational weakest precondition.
@isnad1 id=iff.0h7v.s6.fc13cf7a18a5 from=translated src=- shape=7605bfd7 vocab=89866641
-/
theorem relWP_demonic_iff_forall_support {α β : Type} (x : m₁ α) (y : m₂ β)
    (post : α → β → Prop) :
    RelWP x y post ↔ ∀ a ∈ support x, ∀ b ∈ support y, post a b :=
  Iff.rfl

/-- Exact support makes the demonic relational bind law an equality.
@isnad1 id=strictbi.0h2v.s5.5ff0c26014b4 from=translated src=- shape=7ab5f4fb vocab=9c2ee920
-/
theorem strictBindPropDemonic : StrictBind m₁ m₂ Prop := by
  refine { rwp_bind := ?_ }
  intro α β γ δ x y f g post
  apply propext
  constructor
  · intro h c hc d hd
    obtain ⟨a, ha, hc⟩ := mem_support_bind.mp hc
    obtain ⟨b, hb, hd⟩ := mem_support_bind.mp hd
    exact h a ha b hb c hc d hd
  · intro h a ha b hb c hc d hd
    exact h c (mem_support_bind.mpr ⟨a, ha, hc⟩)
      d (mem_support_bind.mpr ⟨b, hb, hd⟩)

end Demonic

section Angelic

attribute [local instance] mAlgRelOrderedPropAngelic mAlgOrderedPropAngelic

/-- Support characterization of the angelic relational weakest precondition.
@isnad1 id=iff.0h7v.s6.b54b65e03b2b from=translated src=- shape=0ed03740 vocab=f0ccf69d
-/
theorem relWP_angelic_iff_exists_support {α β : Type} (x : m₁ α) (y : m₂ β)
    (post : α → β → Prop) :
    RelWP x y post ↔ ∃ a ∈ support x, ∃ b ∈ support y, post a b :=
  Iff.rfl

/-- Exact support makes the angelic relational bind law an equality.
@isnad1 id=strictbi.0h2v.s5.91667a7aa01a from=translated src=- shape=7ab5f4fb vocab=39da4c5b
-/
theorem strictBindPropAngelic : StrictBind m₁ m₂ Prop := by
  refine { rwp_bind := ?_ }
  intro α β γ δ x y f g post
  apply propext
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, hcd⟩
    exact ⟨c, mem_support_bind.mpr ⟨a, ha, hc⟩,
      d, mem_support_bind.mpr ⟨b, hb, hd⟩, hcd⟩
  · rintro ⟨c, hc, d, hd, hcd⟩
    obtain ⟨a, ha, hc⟩ := mem_support_bind.mp hc
    obtain ⟨b, hb, hd⟩ := mem_support_bind.mp hd
    exact ⟨a, ha, b, hb, c, hc, d, hd, hcd⟩

end Angelic

end MonadAttach
-- Tengoku: root names of this library moved to Tengoku.Polyfun so they do not collide with other libraries (generated)
