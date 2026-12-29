module

public import Tengoku

/-!
# Stable binary relations
-/

@[expose] public section
namespace Tengoku.Leancamcombi end Tengoku.Leancamcombi open Tengoku.Leancamcombi 
variable {α β : Type*} {n : ℕ} {r : α → β → Prop}

def _root_.Tengoku.Leancamcombi.IsOrderPropRelWith (n : ℕ) (r : α → β → Prop) : Prop :=
  ∃ (a : Fin n → α) (b : Fin n → β), ∀ i j, i ≤ j ↔ r (a i) (b j)

def _root_.Tengoku.Leancamcombi.IsOrderPropRel (r : α → β → Prop) : Prop :=
  ∃ (a : ℕ → α) (b : ℕ → β), ∀ i j, i ≤ j ↔ r (a i) (b j)

def _root_.Tengoku.Leancamcombi.IsStableRelWith (n : ℕ) (r : α → β → Prop) : Prop :=
  ∀ (a : Fin n → α) (b : Fin n → β), ∃ i j, ¬ (i ≤ j ↔ r (a i) (b j))

def _root_.Tengoku.Leancamcombi.IsStableRel (r : α → β → Prop) : Prop :=
  ∀ (a : ℕ → α) (b : ℕ → β), ∃ i j, ¬ (i ≤ j ↔ r (a i) (b j))

def _root_.Tengoku.Leancamcombi.IsTreeBoundedRelWith (n : ℕ) (r : α → β → Prop) : Prop :=
  ∀ (a : Vector Bool n → α) (b : ∀ m < n, Vector Bool m → β),
    ∃ (i : Vector Bool n) (m : ℕ) (hmn : m < n) (j : Vector Bool m),
      i.toList <+: j.toList ∧ ¬ (true :: i.toList <+: j.toList ↔ r (a i) (b m hmn j))

@[simp] lemma _root_.Tengoku.Leancamcombi.not_isStableRelWith : ¬ IsStableRelWith n r ↔ IsOrderPropRelWith n r := by
  simp [IsOrderPropRelWith, IsStableRelWith]

@[simp] lemma _root_.Tengoku.Leancamcombi.not_isOrderPropRelWith : ¬ IsOrderPropRelWith n r ↔ IsStableRelWith n r := by
  simp [← not_isStableRelWith]

@[simp] lemma _root_.Tengoku.Leancamcombi.not_isStableRel : ¬ IsStableRel r ↔ IsOrderPropRel r := by
  simp [IsOrderPropRel, IsStableRel]

@[simp] lemma _root_.Tengoku.Leancamcombi.not_isOrderPropRel : ¬ IsOrderPropRel r ↔ IsStableRel r := by simp [← not_isStableRel]
-- Tengoku: root names of this library moved to Tengoku.Leancamcombi so they do not collide with other libraries (generated)
