import Tengoku

namespace OAI

/-!
# Locally nilpotent derivations in one polynomial variable

This file supplies the one-variable derivation step in the proof of
Proposition `prop:rigidity`, §5 of the source manuscript. Over an integral domain of
characteristic zero, a locally nilpotent derivation of `K[X]` maps `X` to
a constant. Local nilpotence is stated explicitly as the vanishing of a
sufficiently high iterate on every polynomial.
-/

namespace StableCoordinate
namespace UnivariateLND

open Polynomial

variable {K : Type*} [CommRing K] [IsDomain K] [CharZero K]

omit [IsDomain K] [CharZero K] in
/-- A derivation of a univariate polynomial algebra is multiplication of
the ordinary derivative by its value on the indeterminate.
@isnad1 id=eq.0h3v.s9.739d4cd71ff7 from=translated src=- shape=cd569fed vocab=3f30ce5e
-/
theorem apply_eq_derivative_mul (D : Derivation K K[X] K[X]) (p : K[X]) :
    D p = p.derivative * D X := by
  simpa using D.map_aeval p (X : K[X])

/-- If the value on `X` has positive degree, a derivation preserves
positive degree. This excludes nilpotence on `X`.
@isnad1 id=lt.2h3v.s9.5f0e7aa0c7d0 from=translated src=- shape=e9216ae5 vocab=a393eac8
-/
theorem natDegree_apply_pos (D : Derivation K K[X] K[X])
    (hD : 0 < (D X).natDegree) {p : K[X]} (hp : 0 < p.natDegree) :
    0 < (D p).natDegree := by
  have hp' : p.derivative ≠ 0 := derivative_ne_zero.mpr (Nat.ne_of_gt hp)
  have hD' : D X ≠ 0 := by
    intro h
    simp [h] at hD
  rw [apply_eq_derivative_mul, natDegree_mul hp' hD', natDegree_derivative]
  omega

/-- Every iterate on `X` retains positive degree if the value on `X`
has positive degree.
@isnad1 id=lt.1h3v.s9.564f179d61f2 from=translated src=- shape=2d6d4160 vocab=d16c4629
-/
theorem natDegree_iterate_X_pos (D : Derivation K K[X] K[X])
    (hD : 0 < (D X).natDegree) (n : ℕ) :
    0 < (((D : K[X] → K[X])^[n]) X).natDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact natDegree_apply_pos D hD ih

/-- Vanishing of one iterate on the indeterminate already forces a
univariate derivation's value on the indeterminate to have degree zero.
@isnad1 id=eq.1h2v.s9.0667670335d4 from=translated src=- shape=a0ab7969 vocab=2de4f3ed
-/
theorem natDegree_apply_X_eq_zero_of_iterate_eq_zero
    (D : Derivation K K[X] K[X])
    (hD : ∃ n : ℕ, ((D : K[X] → K[X])^[n]) X = 0) :
    (D X).natDegree = 0 := by
  by_contra h
  obtain ⟨n, hn⟩ := hD
  have hp := natDegree_iterate_X_pos D (Nat.pos_of_ne_zero h) n
  simp [hn] at hp

/-- The needed rigidity fact: every locally nilpotent derivation of a
one-variable polynomial algebra over a characteristic-zero domain sends
the variable to a constant in the coefficient field.
@isnad1 id=eq.1h2v.s9.e398a85cc167 from=translated src=- shape=28bd602a vocab=ef2e5f35
-/
theorem apply_X_eq_C_of_locallyNilpotent (D : Derivation K K[X] K[X])
    (hD : ∀ p : K[X], ∃ n : ℕ, ((D : K[X] → K[X])^[n]) p = 0) :
    D X = C ((D X).coeff 0) := by
  exact eq_C_of_natDegree_eq_zero
    (natDegree_apply_X_eq_zero_of_iterate_eq_zero D (hD X))

/-- Existential form matching the source's statement `D(X) ∈ K`.
@isnad1 id=ex.1h2v.s9.58677fa18003 from=translated src=- shape=7f204aac vocab=31940e6e
-/
theorem exists_apply_X_eq_C_of_locallyNilpotent (D : Derivation K K[X] K[X])
    (hD : ∀ p : K[X], ∃ n : ℕ, ((D : K[X] → K[X])^[n]) p = 0) :
    ∃ c : K, D X = C c :=
  ⟨(D X).coeff 0, apply_X_eq_C_of_locallyNilpotent D hD⟩

end UnivariateLND
end StableCoordinate

end OAI
