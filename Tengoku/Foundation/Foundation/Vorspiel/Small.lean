module

public import Tengoku.Seed.Logic.Small.Basic

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/
namespace Tengoku.Foundation end Tengoku.Foundation open Tengoku.Foundation
@[expose]
public section

section Small

variable {α : Type uα} {β : Type uβ}

theorem _root_.Tengoku.Foundation.small_preimage_of_injective (f : α → β) (h : Function.Injective f) (s : Set β) [Small.{u} s] :
    Small.{u} (f ⁻¹' s) := small_of_injective (β := s) (f := fun x ↦ ⟨f x, x.prop⟩) fun x y ↦ by
  simp [Function.Injective.eq_iff h, SetCoe.ext_iff]

end Small

end
-- Tengoku: root names of this library moved to Tengoku.Foundation so they do not collide with other libraries (generated)
