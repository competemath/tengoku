import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.DeterminantRing
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.RigidityCoefficients
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.FactorialClosure
import Tengoku

namespace OAI

/-!
# Rigidity helpers on the actual determinant quotient

These results instantiate the general derivation arguments on the exact ring
`k[a,d,b,c,u]/(ac-bd-1)`.  Generator nonvanishing is proved by an algebraic
point, not assumed or inferred from an unproved localization identification.
-/

noncomputable section

namespace StableCoordinate.DeterminantRing

open MvPolynomial

variable (k : Type*) [CommRing k]

/-- The distinguished element of source equation `bun:v`.-/
def v : C k := a k ^ 3 * b k + a k ^ 2 * u k ^ 2 - d k ^ 2

/-- A point at which the factors used by the rigidity argument are nonzero.-/
def factorPoint : C k →ₐ[k] k := lift 1 0 0 1 1 (by simp)

@[simp] theorem factorPoint_a : factorPoint k (a k) = 1 := by simp [factorPoint]
@[simp] theorem factorPoint_d : factorPoint k (d k) = 0 := by simp [factorPoint]
@[simp] theorem factorPoint_u : factorPoint k (u k) = 1 := by simp [factorPoint]

/-- Every element of the determinant ring has a polynomial representative.-/
theorem mk_surjective : Function.Surjective (mk k) :=
  Ideal.Quotient.mk_surjective

/-- A derivation is determined by its five generator values.-/
theorem derivation_eq_zero (D : Derivation k (C k) (C k))
    (ha : D (a k) = 0) (hd : D (d k) = 0) (hb : D (b k) = 0)
    (hc : D (c k) = 0) (hu : D (u k) = 0) : D = 0 := by
  apply DFunLike.ext
  intro z
  obtain ⟨p, rfl⟩ := mk_surjective k z
  change D (mk k p) = 0
  induction p using MvPolynomial.induction_on with
  | C r =>
      change D (algebraMap k (C k) r) = 0
      exact D.map_algebraMap r
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p i hp =>
      rw [map_mul, D.leibniz, hp, smul_zero, add_zero]
      have hi : D (mk k (X i)) = 0 := by
        fin_cases i
        · exact ha
        · exact hd
        · exact hb
        · exact hc
        · exact hu
      rw [hi, smul_zero]

end StableCoordinate.DeterminantRing

end

end OAI
