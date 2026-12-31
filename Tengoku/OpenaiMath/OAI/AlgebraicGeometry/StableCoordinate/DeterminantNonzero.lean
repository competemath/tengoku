import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.DeterminantGradings

namespace OAI

/-!
# Concrete nonvanishing certificates in the determinant quotient

These elementary evaluations verify the nonzero factors used to split the
highest auxiliary part of `v`, without assuming the unproved headline.
-/

noncomputable section

namespace StableCoordinate.Obstruction

open MvPolynomial

variable (k : Type*) [CommRing k]

/-- A specific point where the top auxiliary part and both of its factors are one.-/
def highTestPoint : Fin 5 → k := ![1, 0, 0, 1, 1]

/-- The test point does lie on the determinant hypersurface.
@isnad1 id=eq.0h1v.s7.d9bebfe0e72c from=translated src=- shape=8b67c331 vocab=bf3e85a7
-/
theorem highTestPoint_relation :
    highTestPoint k 0 * highTestPoint k 3 - highTestPoint k 2 * highTestPoint k 1 - 1 = 0 := by
  simp [highTestPoint]

/-- The finite list of displayed generators really generates the actual quotient algebra.
@isnad1 id=eq.0h1v.s11.02287b525246 from=translated src=- shape=cd106738 vocab=1609ac19
-/
theorem adjoin_range_cX : Algebra.adjoin k (Set.range (cX k)) = ⊤ := by
  have heval : MvPolynomial.aeval (cX k) = Ideal.Quotient.mkₐ k (idealC k) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [cX]
  rw [Algebra.adjoin_range_eq_range_aeval, heval]
  exact (AlgHom.range_eq_top _).mpr Ideal.Quotient.mk_surjective

variable [Nontrivial k]

end StableCoordinate.Obstruction

end

end OAI
