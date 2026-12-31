import Tengoku

namespace OAI

/-!
# Additive group law for the polynomial exponential of a derivation

For any polynomial algebra map whose coefficients are the factorially divided
iterates of a derivation, this file proves the iterative coefficient law. The
construction of the polynomial map from local nilpotence is kept separate.
-/

noncomputable section

namespace StableCoordinate.LNDExponentialLaw

open Polynomial

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]

omit [CharZero k] in
lemma iterate_smul (D : Derivation k A A) (n : ℕ) (r : k) (a : A) :
    ((D : A → A)^[n]) (r • a) = r • ((D : A → A)^[n]) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact D.toLinearMap.map_smul r _

lemma inv_factorial_mul_inv_factorial (n m : ℕ) :
    (n.factorial : k)⁻¹ * (m.factorial : k)⁻¹ =
      ((n + m).choose n : k) * ((n + m).factorial : k)⁻¹ := by
  have hn : (n.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hm : (m.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnm : ((n + m).factorial : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + m))
  rw [Nat.cast_add_choose]
  field_simp

omit [CharZero k] in
lemma iterate_zero (D : Derivation k A A) (n : ℕ) :
    ((D : A → A)^[n]) 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_zero]

omit [CharZero k] in
lemma iterate_eq_zero_of_pos (D : Derivation k A A) {a : A}
    (ha : D a = 0) {n : ℕ} (hn : 0 < n) : ((D : A → A)^[n]) a = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  rw [Function.iterate_succ_apply, ha, iterate_zero]

end StableCoordinate.LNDExponentialLaw

end

end OAI
