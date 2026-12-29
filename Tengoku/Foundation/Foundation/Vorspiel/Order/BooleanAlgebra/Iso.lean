module

public import Tengoku.Foundation.Foundation.Vorspiel.Order.BooleanAlgebra.Extension
public import Tengoku.Seed.Order.Ideal

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Countable atomless Boolean algebras are isomorphic

Any two countable, nontrivial, atomless (equivalently, densely ordered) Boolean algebras are
order isomorphic (`iso_of_countable_atomless`).
-/

@[expose] public section
namespace Tengoku.Foundation end Tengoku.Foundation open Tengoku.Foundation 
open BooleanSubalgebra

variable {α β : Type*} [BooleanAlgebra α] [BooleanAlgebra β]

lemma BooleanSubalgebra.coe_bot_finite : ((⊥ : BooleanSubalgebra α) : Set α).Finite := by
  rw [coe_bot]; exact (Set.finite_singleton _).insert _

variable (α β) in
/-- A partial isomorphism between `α` and `β`: an order isomorphism between two finite
Boolean subalgebras.-/
structure _root_.Tengoku.Foundation.PartialIso where
  domSubalg : BooleanSubalgebra α
  codSubalg : BooleanSubalgebra β
  finite_dom : (domSubalg : Set α).Finite
  finite_cod : (codSubalg : Set β).Finite
  iso : domSubalg ≃o codSubalg

namespace Tengoku.Foundation.PartialIso

instance : Preorder (PartialIso α β) where
  le f g := ∃ hA : f.domSubalg ≤ g.domSubalg, ∀ x : f.domSubalg, (g.iso ⟨x, hA x.2⟩ : β) = f.iso x
  le_refl _ := ⟨le_refl _, fun _ ↦ rfl⟩
  le_trans _ _ _ := fun ⟨hfg, hfg'⟩ ⟨hgh, hgh'⟩ ↦
    ⟨hfg.trans hgh, fun x ↦ (hgh' ⟨x, hfg x.2⟩).trans (hfg' x)⟩

noncomputable instance [Nontrivial α] [Nontrivial β] : Inhabited (PartialIso α β) :=
  ⟨⟨⊥, ⊥, coe_bot_finite, coe_bot_finite, botOrderIso⟩⟩

def comm : PartialIso α β → PartialIso β α :=
  fun f => ⟨f.codSubalg, f.domSubalg, f.finite_cod, f.finite_dom, f.iso.symm⟩

section

variable {f g : PartialIso α β}

lemma le_def :
    f ≤ g ↔ ∃ hA : f.domSubalg ≤ g.domSubalg,
      ∀ x : f.domSubalg, (g.iso ⟨x, hA x.2⟩ : β) = f.iso x := Iff.rfl

lemma cod_le_of_le (hfg : f ≤ g) : f.codSubalg ≤ g.codSubalg := by
  obtain ⟨hA, hval⟩ := hfg
  intro v hv
  have h : (g.iso ⟨f.iso.symm ⟨v, hv⟩, hA (f.iso.symm ⟨v, hv⟩).2⟩ : β) = v := by
    rw [hval, OrderIso.apply_symm_apply]
  exact h ▸ (g.iso _).2

lemma symm_agree_of_le (hfg : f ≤ g) (v : f.codSubalg) :
    (g.iso.symm ⟨v, cod_le_of_le hfg v.2⟩ : α) = f.iso.symm v := by
  obtain ⟨hA, hval⟩ := id hfg
  have h : g.iso ⟨f.iso.symm v, hA (f.iso.symm v).2⟩ = ⟨v, cod_le_of_le hfg v.2⟩ :=
    Subtype.ext (by rw [hval, OrderIso.apply_symm_apply])
  rw [← h, OrderIso.symm_apply_apply]

lemma comm_le_comm (hfg : f ≤ g) : f.comm ≤ g.comm :=
  ⟨cod_le_of_le hfg, symm_agree_of_le hfg⟩

variable {I : Order.Ideal (PartialIso α β)}

lemma eval_eq_of_mem_of_mem (hf : f ∈ I) (hg : g ∈ I) {a : α}
    (haf : a ∈ f.domSubalg) (hag : a ∈ g.domSubalg) :
    (f.iso ⟨a, haf⟩ : β) = g.iso ⟨a, hag⟩ := by
  obtain ⟨m, _, ⟨_, hfm⟩, ⟨_, hgm⟩⟩ := I.directed f hf g hg
  rw [← hfm ⟨a, haf⟩, ← hgm ⟨a, hag⟩]

lemma symm_eval_eq_of_mem_of_mem (hf : f ∈ I) (hg : g ∈ I) {b : β}
    (hbf : b ∈ f.codSubalg) (hbg : b ∈ g.codSubalg) :
    (f.iso.symm ⟨b, hbf⟩ : α) = g.iso.symm ⟨b, hbg⟩ := by
  obtain ⟨m, _, hfm, hgm⟩ := I.directed f hf g hg
  rw [← symm_agree_of_le hfm ⟨b, hbf⟩, ← symm_agree_of_le hgm ⟨b, hbg⟩]

end

end Tengoku.Foundation.PartialIso

open Tengoku.Foundation.PartialIso
-- Tengoku: root names of this library moved to Tengoku.Foundation so they do not collide with other libraries (generated)
