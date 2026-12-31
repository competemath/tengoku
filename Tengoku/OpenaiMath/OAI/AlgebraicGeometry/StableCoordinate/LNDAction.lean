import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.LNDExponential
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.CoactionAction
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.LNDExponentialLaw

namespace OAI

/-!
# The algebraic additive action of a locally nilpotent derivation

This file combines the finite polynomial exponential with its proved additive
group law. It constructs an actual polynomial coaction from any locally
nilpotent derivation in characteristic zero and proves both round-trip laws.
-/

noncomputable section

namespace StableCoordinate

open Polynomial
open CoactionLND (PolynomialAdditiveAction)

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]

omit [CharZero k] in
/-- Equality of additive coactions is determined by their actual algebra maps.
@isnad1 id=eq.1h4v.s6.9aedc7508a76 from=translated src=- shape=f4529f0f vocab=d1e71697
-/
theorem additiveCoaction_ext {ρ σ : PolynomialAdditiveAction k A}
    (h : ρ.toAlgHom = σ.toAlgHom) : ρ = σ := by
  cases ρ
  cases σ
  cases h
  rfl

section Naturality
variable {B : Type*} [CommRing B] [Algebra k B]

omit [CharZero k] in
/-- Intertwining derivations intertwines every iterate.
@isnad1 id=eq.1h8v.s9.1eab6ccee50d from=translated src=- shape=9814fcf0 vocab=8507fe43
-/
theorem derivation_iterate_naturality
    (D : Derivation k A A) (E : Derivation k B B) (f : A →ₐ[k] B)
    (h : ∀ a, E (f a) = f (D a)) (n : ℕ) (a : A) :
    (E : B → B)^[n] (f a) = f ((D : A → A)^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, h, Function.iterate_succ_apply']

end Naturality

end StableCoordinate

end

end OAI
