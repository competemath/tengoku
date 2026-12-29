module

public import Tengoku.Leancamcombi.CamCombi.StableCombi.Rel
public import Tengoku

@[expose] public section
namespace Tengoku.Leancamcombi end Tengoku.Leancamcombi open Tengoku.Leancamcombi 
variable {G : Type*} [Group G] {n : ℕ} {A : Set G}

@[to_additive] def _root_.Tengoku.Leancamcombi.IsMulOrderPropWith (n : ℕ) (A : Set G) : Prop := IsOrderPropRelWith n (· * · ∈ A)

@[to_additive] def _root_.Tengoku.Leancamcombi.IsMulOrderProp (A : Set G) : Prop := IsOrderPropRel (· * · ∈ A)

@[to_additive] def _root_.Tengoku.Leancamcombi.IsMulStableWith (n : ℕ) (A : Set G) : Prop := IsStableRelWith n (· * · ∈ A)

@[to_additive] def _root_.Tengoku.Leancamcombi.IsMulStable (A : Set G) : Prop := IsStableRel (· * · ∈ A)

@[to_additive]
def _root_.Tengoku.Leancamcombi.IsMulTreeBoundedWith (n : ℕ) (A : Set G) : Prop := IsTreeBoundedRelWith n (· * · ∈ A)

@[to_additive (attr := simp)]
lemma _root_.Tengoku.Leancamcombi.not_isMulStableWith : ¬ IsMulStableWith n A ↔ IsMulOrderPropWith n A := not_isStableRelWith

@[to_additive (attr := simp)]
lemma _root_.Tengoku.Leancamcombi.not_isMulOrderPropWith : ¬ IsMulOrderPropWith n A ↔ IsMulStableWith n A :=
  not_isOrderPropRelWith

@[to_additive (attr := simp)]
lemma _root_.Tengoku.Leancamcombi.not_isMulStable : ¬ IsMulStable A ↔ IsMulOrderProp A := not_isStableRel

@[to_additive (attr := simp)]
lemma _root_.Tengoku.Leancamcombi.not_isMulOrderProp : ¬ IsMulOrderProp A ↔ IsMulStable A := not_isOrderPropRel
-- Tengoku: root names of this library moved to Tengoku.Leancamcombi so they do not collide with other libraries (generated)
