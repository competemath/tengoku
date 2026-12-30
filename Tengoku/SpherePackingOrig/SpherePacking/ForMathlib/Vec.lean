module

public import Tengoku

/-!
# Vectors

Auxiliary lemmas about finite vectors.
-/

@[expose] public section
namespace Tengoku.SpherePackingOrig end Tengoku.SpherePackingOrig open Tengoku.SpherePackingOrig 
variable {m : ℕ} {α : Type*}

namespace Matrix

-- TODO: Decide whether we want this in Mathlib (Data/Fin/VecNotation)

/--
@isnad1 id=eq.0h4v.s6.c16a3b972c6d from=translated src=- shape=fad794e3 vocab=60dab4c6
-/
@[simp]
theorem cons_val_five (x : α) (u : Fin m.succ.succ.succ.succ.succ → α) :
    vecCons x u 5 = vecHead (vecTail (vecTail (vecTail (vecTail u)))) :=
  rfl

/--
@isnad1 id=eq.0h4v.s6.c87886fabc19 from=translated src=- shape=7432e752 vocab=60dab4c6
-/
@[simp]
theorem cons_val_six (x : α) (u : Fin m.succ.succ.succ.succ.succ.succ → α) :
    vecCons x u 6 = vecHead (vecTail (vecTail (vecTail (vecTail (vecTail u))))) :=
  rfl

/--
@isnad1 id=eq.0h4v.s6.cfc1b21595c1 from=translated src=- shape=d97f25c7 vocab=60dab4c6
-/
@[simp]
theorem cons_val_seven (x : α) (u : Fin m.succ.succ.succ.succ.succ.succ.succ → α) :
    vecCons x u 7 = vecHead (vecTail (vecTail (vecTail (vecTail (vecTail (vecTail u)))))) :=
  rfl

end Matrix
-- Tengoku: root names of this library moved to Tengoku.SpherePackingOrig so they do not collide with other libraries (generated)
