import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.LaurentPresentation
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.ModificationPieces

namespace OAI

/-!
# The degeneration embeds into the affine-modification Laurent model

This file uses the canonical source map from `LaurentPresentation` and
identifies its image with the extended Rees algebra.  Injectivity is supplied
by the separate localization/domain argument; it is not assumed here.
-/

noncomputable section

namespace StableCoordinate.ModificationEmbedding

open MvPolynomial
open scoped LaurentPolynomial

namespace LP
abbrev C {R : Type*} [CommRing R] := LaurentPolynomial.C (R := R)
abbrev T {R : Type*} [CommRing R] := LaurentPolynomial.T (R := R)
end LP

open Obstruction

variable (k : Type*) [CommRing k]

/-- Alias for the canonical source-ordered Laurent coordinate values.-/
abbrev values := LaurentPresentation.laurentValues k

/-- Polynomial evaluation before taking the degeneration quotient.-/
def polynomialMap : P k 5 →ₐ[k] LaurentPolynomial (B k) :=
  MvPolynomial.aeval (values k)

/--
@isnad1 id=eq.0h2v.s9.34c3bfb4d4b8 from=translated src=- shape=99f07283 vocab=fcd81e40
-/
@[simp]
theorem polynomialMap_X (i : Fin 5) :
    polynomialMap k (X i) = values k i :=
  MvPolynomial.aeval_X _ _

/-- Alias for the canonical map from `G` to `B[τ,τ⁻¹]`.-/
abbrev toLaurent := LaurentPresentation.toLaurentBase k

/--
@isnad1 id=eq.0h2v.s11.0fb85e3c0fe9 from=translated src=- shape=316450e8 vocab=989b225e
-/
@[simp]
theorem toLaurent_mk (p : P k 5) :
    toLaurent k (Ideal.Quotient.mk (idealG k) p) = polynomialMap k p :=
  rfl

/--
@isnad1 id=eq.0h2v.s9.26bd07e45aae from=translated src=- shape=d22f8ec8 vocab=9aeed0f4
-/
@[simp]
theorem toLaurent_gX (i : Fin 5) :
    toLaurent k (gX k i) = values k i :=
  LaurentPresentation.toLaurentBase_gX k i

/--
@isnad1 id=mem.0h2v.s9.8071fd7f2521 from=translated src=- shape=2bb67c69 vocab=94576cba
-/
theorem values_mem (i : Fin 5) :
    values k i ∈ ModificationPieces.modification (I k) := by
  fin_cases i
  · exact ModificationPieces.T_one_mem_modification _
  · exact (ModificationPieces.modification (I k)).algebraMap_mem _
  · exact (ModificationPieces.modification (I k)).algebraMap_mem _
  · apply ModificationPieces.numerator_mem_modification
    exact Ideal.subset_span (by simp)
  · apply ModificationPieces.numerator_mem_modification
    exact Ideal.subset_span (by simp)

/--
@isnad1 id=mem.0h2v.s10.3cbf139ed073 from=translated src=- shape=962a5581 vocab=0d62dd91
-/
theorem polynomialMap_mem (p : P k 5) :
    polynomialMap k p ∈ ModificationPieces.modification (I k) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      simp only [polynomialMap, MvPolynomial.aeval_C, LaurentPolynomial.algebraMap_apply]
      exact (ModificationPieces.modification (I k)).algebraMap_mem _
  | add p q hp hq =>
      rw [map_add]
      exact (ModificationPieces.modification (I k)).add_mem hp hq
  | mul_X p i hp =>
      rw [map_mul, polynomialMap_X]
      exact (ModificationPieces.modification (I k)).mul_mem hp (values_mem k i)

/-- Every element of the actual source degeneration lands in the affine modification.
@isnad1 id=mem.0h2v.s10.634a6d84bd9c from=translated src=- shape=8ec4cd39 vocab=4810246f
-/
theorem toLaurent_mem (a : G k) :
    toLaurent k a ∈ ModificationPieces.modification (I k) := by
  induction a using Quotient.inductionOn with
  | h p => exact polynomialMap_mem k p

/-- The canonical map's image is a `B`-subalgebra, since the base map is a
section on constant Laurent polynomials.-/
def imageSubalgebra : Subalgebra (B k) (LaurentPolynomial (B k)) where
  carrier := Set.range (toLaurent k)
  zero_mem' := ⟨0, map_zero _⟩
  one_mem' := ⟨1, map_one _⟩
  add_mem' := by
    rintro p q ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add _ _ _⟩
  mul_mem' := by
    rintro p q ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, map_mul _ _ _⟩
  algebraMap_mem' r :=
    ⟨LaurentPresentation.baseMap k r, LaurentPresentation.toLaurentBase_baseMap k r⟩

/-- Exact affine-modification image, with the actual source's two-generator center.
@isnad1 id=eq.0h1v.s8.5c927b181589 from=translated src=- shape=bccd68e3 vocab=cd165e94
-/
theorem image_eq_modification :
    imageSubalgebra k = ModificationPieces.modification (I k) := by
  apply le_antisymm
  · rintro p ⟨a, rfl⟩
    exact toLaurent_mem k a
  · rw [I, ModificationPieces.modification_pair_eq]
    apply Algebra.adjoin_le
    rintro p (rfl | rfl | rfl)
    · exact ⟨gX k 0, toLaurent_gX k 0⟩
    · exact ⟨gX k 3, toLaurent_gX k 3⟩
    · exact ⟨gX k 4, toLaurent_gX k 4⟩

/--
@isnad1 id=eq.0h1v.s10.f5c12fba24b0 from=translated src=- shape=ce032b99 vocab=9d734bfc
-/
theorem range_toLaurent :
    Set.range (toLaurent k) = (ModificationPieces.modification (I k) : Set _) := by
  change (imageSubalgebra k : Set (LaurentPolynomial (B k))) = _
  rw [image_eq_modification]

end StableCoordinate.ModificationEmbedding

end

end OAI
