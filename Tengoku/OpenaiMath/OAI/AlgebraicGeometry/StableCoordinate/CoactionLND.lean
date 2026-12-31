import Tengoku

namespace OAI

/-!
# Differentiating polynomial additive actions

This file supplies the algebraic additive-action to locally nilpotent derivation
interface used when the line-bundle lift is restricted to its punctured total
space.  The action law is an equality of bivariate polynomials, not a merely
pointwise identity.  No reducedness or characteristic-zero hypothesis is needed
for the forward implication.
-/

noncomputable section

namespace StableCoordinate.CoactionLND

open Polynomial

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

/-- A polynomial additive-group action on an affine algebra, in contravariant
form. In `coassoc`, the outer polynomial variable is the second parameter and
the inner variable is the first parameter.-/
structure PolynomialAdditiveAction where
  toAlgHom : A →ₐ[k] A[X]
  identity : ∀ a, (toAlgHom a).coeff 0 = a
  coassoc : ∀ a,
    (toAlgHom a).map toAlgHom.toRingHom =
      taylor (X : A[X]) ((toAlgHom a).map (C : A →+* A[X]))

variable {k A}

/-- Hasse derivatives commute with coefficient homomorphisms.-/
lemma hasseDeriv_map {B : Type*} [CommRing B] (f : A →+* B)
    (p : A[X]) (n : ℕ) :
    hasseDeriv n (p.map f) = (hasseDeriv n p).map f := by
  ext j
  simp only [hasseDeriv_coeff, coeff_map, map_mul, map_natCast]

/-- Reading the outer coefficient of the universal translate gives a Hasse
 derivative in the inner variable.-/
lemma coeff_universal_translate (p : A[X]) (n : ℕ) :
    (taylor (X : A[X]) (p.map (C : A →+* A[X]))).coeff n =
      hasseDeriv n p := by
  rw [taylor_coeff, hasseDeriv_map, eval_map, eval₂_C_X]

namespace PolynomialAdditiveAction

variable (α : PolynomialAdditiveAction k A)

/-- The coefficient of the action parameter is its infinitesimal derivation.-/
def derivation : Derivation k A A where
  toFun a := (α.toAlgHom a).coeff 1
  map_add' a b := by simp
  map_smul' r a := by simp
  map_one_eq_zero' := by simp [coeff_one]
  leibniz' a b := by
    change (α.toAlgHom (a * b)).coeff 1 = a • (α.toAlgHom b).coeff 1 + b • (α.toAlgHom a).coeff 1
    simp only [map_mul, mul_coeff_one, α.identity, smul_eq_mul]
    ring

@[simp] theorem derivation_apply (a : A) :
    α.derivation a = (α.toAlgHom a).coeff 1 := rfl

end PolynomialAdditiveAction

end StableCoordinate.CoactionLND

end

end OAI
