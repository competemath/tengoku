import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.FactorialClosure
import Tengoku

namespace OAI

/-!
# Homogeneous locally nilpotent derivations on a Laurent polynomial ring

The degree convention in the manuscript is `deg τ = -1`. Thus a derivation
of degree `m` maps constants to Laurent monomials with exponent `-m`.
We use the exponent `q` directly, so the source application takes `q = -m`.
-/

noncomputable section

namespace StableCoordinate.LaurentDescent

open LaurentPolynomial Function
open scoped LaurentPolynomial

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Vanishing of a derivation on `T` implies vanishing on every integral power.
@isnad1 id=eq.1h4v.s9.ab461f479168 from=translated src=- shape=0441eaf2 vocab=e2c54de4
-/
theorem derivation_T_eq_zero (D : Derivation k A[T;T⁻¹] A[T;T⁻¹])
    (hT : D (T 1) = 0) (n : ℤ) : D (T n) = 0 := by
  have hneg : D (T (-1)) = 0 := by
    simpa [hT] using D.leibniz_invOf (T 1)
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [T_add, D.leibniz, hT, ih]
    simp
  | pred n ih =>
    rw [sub_eq_add_neg, T_add, D.leibniz, hneg, ih]
    simp

/-- Constants followed by a specified coefficient of the derivation.-/
def coefficientLinear (D : Derivation k A[T;T⁻¹] A[T;T⁻¹]) (q : ℤ) : A →ₗ[k] A where
  toFun a := (D (C a)).coeff q
  map_add' a b := by simp
  map_smul' r a := by
    change (D ((IsScalarTower.toAlgHom k A A[T;T⁻¹]) (r • a))).coeff q = _
    rw [map_smul, Derivation.map_smul]
    rfl

/-- The precise homogeneous-on-constants condition needed for Laurent descent.-/
def HomogeneousOnConstants (D : Derivation k A[T;T⁻¹] A[T;T⁻¹]) (q : ℤ) : Prop :=
  ∀ a : A, D (C a) = C ((D (C a)).coeff q) * T q

/-- A derivation on the Laurent ring is determined by constants and `T`.
@isnad1 id=eq.2h3v.s10.51b5530932d7 from=translated src=- shape=3fe75c91 vocab=c53656f1
-/
theorem derivation_eq_zero_of_constants (D : Derivation k A[T;T⁻¹] A[T;T⁻¹])
    (hC : ∀ a : A, D (C a) = 0) (hT : D (T 1) = 0) : D = 0 := by
  apply Derivation.ext
  intro p
  change D p = 0
  induction p using LaurentPolynomial.induction_on' with
  | add p p' hp hp' => simp [map_add, hp, hp']
  | C_mul_T n a => simp [D.leibniz, hC, derivation_T_eq_zero D hT]

end StableCoordinate.LaurentDescent

end

end OAI
