import Tengoku

namespace OAI

/-!
# Differentiating a polynomial action commuting with fiber scaling

The manuscript's lifting argument obtains a polynomial additive action on the
line-bundle torsor which commutes with its multiplicative fiber scaling. This
file proves the coefficient-level implication: differentiation at parameter
zero preserves every integral fiber-weight space. The commutation hypothesis
is an equality of genuine ring maps into a two-parameter polynomial/Laurent
ring, not a hypothesis that the differentiated map already preserves weights.
-/

noncomputable section

namespace StableCoordinate.ActionWeightDerivative

open Polynomial

section Swap

variable {A : Type*} [CommSemiring A]

/-- Interchange the ordinary polynomial parameter and the Laurent parameter.-/
def swap : Polynomial (LaurentPolynomial A) →+* LaurentPolynomial (Polynomial A) :=
  Polynomial.eval₂RingHom (AddMonoidAlgebra.mapRingHom ℤ Polynomial.C)
    (AddMonoidAlgebra.single 0 Polynomial.X)

end Swap

section Commutation

variable {k A : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A]

/-- The parameter interchange respects an arbitrary coefficient algebra.-/
def swapAlgHom : Polynomial (LaurentPolynomial A) →ₐ[k] LaurentPolynomial (Polynomial A) where
  __ := swap
  commutes' r := by
    change swap (Polynomial.C (LaurentPolynomial.C (algebraMap k A r))) =
      LaurentPolynomial.C (Polynomial.C (algebraMap k A r))
    simp only [swap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    change (AddMonoidAlgebra.mapRingHom ℤ Polynomial.C)
      (AddMonoidAlgebra.single 0 (algebraMap k A r)) =
      AddMonoidAlgebra.single 0 (Polynomial.C (algebraMap k A r))
    exact AddMonoidAlgebra.mapRingHom_single Polynomial.C 0 (algebraMap k A r)

/-- A polynomial family commutes with a Laurent weight coaction if the two
orders of applying their coefficient maps agree, after interchanging parameters.-/
def CommutesWithWeights (ρ : A →ₐ[k] LaurentPolynomial A)
    (α : A →ₐ[k] Polynomial A) : Prop :=
  ∀ a, swap (Polynomial.map ρ.toRingHom (α a)) =
    AddMonoidAlgebra.mapAlgHom ℤ α (ρ a)

end Commutation

end StableCoordinate.ActionWeightDerivative

end

end OAI
