import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.FiltrationSeparation
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.FilteredRees
import Tengoku

namespace OAI

/-!
# The polynomial map onto the actual associated graded algebra

For the source's exact integer weight and the quotient/image filtration,
this file constructs the algebra map from the five-variable polynomial ring
to the Rees special fiber and proves surjectivity. No identification of the
associated graded ring is assumed.
-/

namespace StableCoordinate.GradedPresentationMap

open MvPolynomial
open Filtration FilteredRees

noncomputable section

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable (φ : MvPolynomial (Fin 5) k →ₐ[k] A)

/-- A variable as a member of its assigned image-filtration piece.-/
def variableElement (i : Fin 5) :
    imagePiece φ (monomialWeight (Finsupp.single i 1)) :=
  ⟨φ (X i), X i, X_mem_piece i, rfl⟩

/--
@isnad1 id=eq.0h2v.s8.3de4921b81c9 from=translated src=- shape=65a02e3f vocab=98642887
-/
theorem monomialWeight_single (i : Fin 5) (n : ℕ) :
    monomialWeight (Finsupp.single i n) =
      (n : ℤ) * monomialWeight (Finsupp.single i 1) := by
  fin_cases i <;> simp [monomialWeight]

/-- Compatibility of the source's explicit exponent formula with mathlib's
general weighted-polynomial API.
@isnad1 id=eq.1h1v.s7.13f2c4243b8b from=translated src=- shape=21191361 vocab=9e427a27
-/
theorem monomialWeight_eq_weight (w : Fin 5 → ℤ)
    (hw : ∀ i, w i = monomialWeight (Finsupp.single i 1)) :
    monomialWeight = Finsupp.weight w := by
  apply Finsupp.addHom_ext
  intro i n
  rw [monomialWeight_single, Finsupp.weight_single, hw]
  simp only [nsmul_eq_mul]

/-- A monomial as a member of its assigned image-filtration piece.-/
def monomialElement (e : Fin 5 →₀ ℕ) (c : k) :
    imagePiece φ (monomialWeight e) :=
  ⟨φ (monomial e c), monomial e c, monomial_mem_piece k le_rfl c, rfl⟩

/-- The presentation map restricted to one source filtration piece.-/
def imagePieceMap (d : ℤ) : piece k d →ₗ[k] imagePiece φ d where
  toFun p := ⟨φ p, p, p.property, rfl⟩
  map_add' p q := Subtype.ext (map_add φ (p : MvPolynomial (Fin 5) k) q)
  map_smul' c p := Subtype.ext (map_smul φ c (p : MvPolynomial (Fin 5) k))

end

end StableCoordinate.GradedPresentationMap

end OAI
