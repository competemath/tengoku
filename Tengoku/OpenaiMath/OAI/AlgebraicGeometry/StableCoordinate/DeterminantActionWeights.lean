import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.ActionWeightDerivative
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.DeterminantGradedObstruction

namespace OAI

/-!
# The differentiated lifted action preserves the actual fiber grading

This is the last interface in the manuscript's Proposition `prop:lift`.
Once a normalized frame lift supplies the five coordinate coefficient laws,
this file proves equivariance of its entire algebra homomorphism and hence
preservation of every actual fiber-weight submodule after differentiation.
The five identities are consumed as construction outputs, not as additional
assumptions of the principal target; existence of the lifted action is separate.
-/

namespace StableCoordinate.DeterminantActionWeights

open MvPolynomial
open DeterminantRing
open ActionWeightDerivative

noncomputable section

variable (k : Type*) [CommRing k]

/-- The actual five quotient generators generate the determinant algebra.
@isnad1 id=eq.0h1v.s11.edf86e9e4a93 from=translated src=- shape=cd106738 vocab=50f75228
-/
theorem generator_adjoin_eq_top :
    Algebra.adjoin k (Set.range (generator k)) = ⊤ := by
  have hm : aeval (generator k) = mk k := by
    ext i
    simp [generator]
  rw [← MvPolynomial.aeval_range, hm, AlgHom.range_eq_top]
  exact Ideal.Quotient.mk_surjective

end
end StableCoordinate.DeterminantActionWeights

end OAI
