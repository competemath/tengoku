import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.GradedDegeneration
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.LaurentPresentation
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.LaurentWeightedMap
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.LaurentLNDDescent

namespace OAI

/-!
# Homogeneity through the source's actual Laurent presentation

The integer grading on `G` is the quotient grading with generator weights
`(-1,0,0,1,1)`.  The canonical map into the Laurent algebra over the quadric
ring sends degree `n` to the single Laurent exponent `-n`.  In particular,
a homogeneous derivation of degree `m`, when intertwined with a derivation
on that Laurent algebra, satisfies the precise homogeneity hypothesis of
`LaurentDescent` with exponent `-m`.
-/

noncomputable section

namespace StableCoordinate.SourceLocalizedDerivation

open MvPolynomial LaurentPolynomial
open StableCoordinate.Obstruction
open scoped LaurentPolynomial

variable (k : Type*) [CommRing k]

/-- The coefficient part of the five canonical Laurent generator images.-/
def generatorCoefficients : Fin 5 → B k :=
  ![1, sB k, bX k 3, f0 k, g0 k]

/-- The canonical generator images have exactly the assigned integer weights.
@isnad1 id=eq.0h2v.s10.b3bc4a49f128 from=translated src=- shape=94ddd682 vocab=964e28a7
-/
theorem toLaurentBase_generator (i : Fin 5) :
    LaurentPresentation.toLaurentBase k (gX k i) =
      LaurentPolynomial.C (generatorCoefficients k i) *
        LaurentPolynomial.T (-presentationWeight i) := by
  fin_cases i <;>
    simp [LaurentPresentation.laurentValues, generatorCoefficients, presentationWeight]

/-- A homogeneous representative maps to its expected Laurent monomial.
@isnad1 id=eq.1h3v.s11.ac8ca9b9cd53 from=translated src=- shape=3db43de3 vocab=6415e896
-/
theorem toLaurentBase_mk_homogeneous {p : P k 5} {n : ℤ}
    (hp : p.IsWeightedHomogeneous presentationWeight n) :
    LaurentPresentation.toLaurentBase k (Ideal.Quotient.mk (idealG k) p) =
      LaurentPolynomial.C (aeval (generatorCoefficients k) p) *
        LaurentPolynomial.T (-n) := by
  exact LaurentWeightedMap.map_homogeneous presentationWeight (generatorCoefficients k)
    ((LaurentPresentation.toLaurentBase k).comp (Ideal.Quotient.mkₐ k (idealG k)))
    (fun i => toLaurentBase_generator k i) hp

/-- The two constructions of the canonical quadric map agree.
@isnad1 id=eq.0h1v.s8.e6155fcda391 from=translated src=- shape=77f5ed07 vocab=8d9d77cd
-/
theorem baseMap_eq_baseToDegeneration :
    LaurentPresentation.baseMap k = baseToDegeneration k := by
  apply Ideal.Quotient.algHom_ext k
  apply MvPolynomial.algHom_ext
  intro i
  change LaurentPresentation.baseMap k (bX k i) = baseToDegeneration k (bX k i)
  simp only [LaurentPresentation.baseMap_bX, baseToDegeneration_bX]
  rfl

/-- The existing Laurent-presentation base map has degree-zero image.
@isnad1 id=mem.0h2v.s10.a950f18eebe0 from=translated src=- shape=0da1a15c vocab=7c03fa35
-/
theorem baseMap_mem_piece (b : B k) :
    LaurentPresentation.baseMap k b ∈ gPiece k 0 := by
  rw [baseMap_eq_baseToDegeneration]
  exact baseToDegeneration_mem_piece k b

end StableCoordinate.SourceLocalizedDerivation

end

end OAI
