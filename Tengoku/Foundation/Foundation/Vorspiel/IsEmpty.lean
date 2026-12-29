module

public import Tengoku.Seed.Basic.Denumerable
public import Tengoku.Seed.Basic.ExistsUnique
public import Tengoku.Seed.Basic.IsEmpty.Basic
public import Tengoku.Seed.Basic.IsEmpty.Defs
public import Tengoku.Seed.Basic.Logic.Basic
public import Tengoku.Seed.Basic.Logic.Lemmas
public import Tengoku.Seed.Basic.Nonempty
public import Tengoku.Seed.Basic.Nontrivial.Basic
public import Tengoku.Seed.Basic.Nontrivial.Defs
public import Tengoku.Seed.Basic.Unique
public import Tengoku.Seed.Basic.UnivLE

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

@[expose] public section

namespace IsEmpty
variable {o : Sort u} (h : IsEmpty o)

lemma eq_elim' {α : Sort*} (f : o → α) : f = h.elim' := funext h.elim

lemma eq_elim {α : Sort*} (f : o → α) : f = h.elim := funext h.elim

end IsEmpty

end
