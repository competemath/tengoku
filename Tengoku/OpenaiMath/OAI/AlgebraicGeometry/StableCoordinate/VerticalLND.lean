import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.ChartLNDConstant
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.DeterminantIntersection
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.RigidityCoefficients
import Tengoku

namespace OAI

/-!
# Vertical locally nilpotent derivations of the determinant ring

The vertical-coefficient step is the assertion in Section 5 that a locally
nilpotent derivation fixing `a,d,u` has coefficient in `k[a,d,u]`.  The
coefficient is the actual element `c * D b - b * D c` of the determinant-one
quotient, not an assumed polynomial representative.
-/

noncomputable section

namespace StableCoordinate.VerticalLND

open DeterminantRing

variable {k : Type*} [CommRing k]

/-- Fixing the three displayed variables means fixing the entire polynomial
coefficient subalgebra; no algebraic-independence assumption is inserted.
@isnad1 id=eq.3h3v.s12.1180c412fe3f from=translated src=- shape=6d651c1f vocab=9b1bd3a6
-/
theorem annihilates_baseMap (D : Derivation k (DeterminantRing.C k) (DeterminantRing.C k))
    (ha : D (a k) = 0) (hd : D (d k) = 0) (hu : D (u k) = 0) :
    ∀ p : Base k, D (baseMap p) = 0 := by
  apply DerivationScalarUpgrade.annihilates_mvPolynomial D baseMap
  intro i
  fin_cases i
  · simpa using ha
  · simpa using hd
  · simpa using hu

/-- The source's common coefficient in the two remaining generator values.-/
def coefficient (D : Derivation k (DeterminantRing.C k) (DeterminantRing.C k)) :
    DeterminantRing.C k := rigidityCoefficient D (b k) (c k)

/-- The coefficient formulas hold in the exact determinant quotient.
@isnad1 id=and.2h2v.s11.cf85863057e3 from=translated src=- shape=35d1399c vocab=1aa97ab2
-/
theorem coefficient_equations
    (D : Derivation k (DeterminantRing.C k) (DeterminantRing.C k))
    (ha : D (a k) = 0) (hd : D (d k) = 0) :
    D (b k) = a k * coefficient D ∧ D (c k) = d k * coefficient D :=
  derivation_rigidityCoefficient D (a k) (d k) (b k) (c k)
    (determinant_relation k) ha hd

section CharacteristicZero

variable {K : Type*} [Field K] [CharZero K]

end CharacteristicZero

end StableCoordinate.VerticalLND

end

end OAI
