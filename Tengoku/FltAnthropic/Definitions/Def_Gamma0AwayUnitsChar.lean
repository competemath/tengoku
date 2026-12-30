import Tengoku.FltAnthropic.Definitions.Def_Gamma0Away
import Tengoku.FltAnthropic.Definitions.Def_Gamma0UnitsChar
import Tengoku.FltAnthropic.Definitions.Def_IharaAmalgamMap
import Tengoku.Seed.Data.ZMod.Basic

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

namespace Ihara

open Matrix

open scoped MatrixGroups

variable (N q : ℕ)

/--
@isnad1 id=isunit.1h2v.s5.f870f9481c8f from=translated src=- shape=a6d0bedf vocab=668be4be
-/
theorem isUnit_intCast_q (hNq : Nat.Coprime N q) : IsUnit (((q : ℤ) : ZMod N)) := by
  have h : ((ZMod.unitOfCoprime q hNq.symm : (ZMod N)ˣ) : ZMod N) = (((q : ℤ)) : ZMod N) := by
    rw [ZMod.coe_unitOfCoprime, Int.cast_natCast]
  exact h ▸ (ZMod.unitOfCoprime q hNq.symm).isUnit

noncomputable def zAwayToZMod (hNq : Nat.Coprime N q) : ZAway q →+* ZMod N :=
  IsLocalization.Away.lift (S := ZAway q) (g := Int.castRingHom (ZMod N)) (q : ℤ)
    (by rw [eq_intCast]; exact isUnit_intCast_q N q hNq)

/--
@isnad1 id=eq.1h3v.s8.08484a68b780 from=translated src=- shape=a7009726 vocab=9e8f5314
-/
@[simp]
theorem zAwayToZMod_algebraMap (hNq : Nat.Coprime N q) (a : ℤ) :
    zAwayToZMod N q hNq (algebraMap ℤ (ZAway q) a) = (a : ZMod N) := by
  rw [zAwayToZMod, IsLocalization.Away.lift_eq, eq_intCast]

/--
@isnad1 id=eq.1h2v.s7.70c6f60e6afa from=translated src=- shape=60d12504 vocab=4ed29395
-/
theorem zAwayToZMod_natCast_self (hNq : Nat.Coprime N q) :
    zAwayToZMod N q hNq (N : ZAway q) = 0 := by
  have h : ((N : ℕ) : ZAway q) = algebraMap ℤ (ZAway q) ((N : ℕ) : ℤ) := by simp
  rw [h, zAwayToZMod_algebraMap, Int.cast_natCast, ZMod.natCast_self]

end Ihara
