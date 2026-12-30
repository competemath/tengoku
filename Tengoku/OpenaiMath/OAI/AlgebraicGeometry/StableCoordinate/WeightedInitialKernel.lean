import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.WeightedInitial
import Tengoku

namespace OAI

/-!
# The homogeneous kernel criterion for a principal filtered quotient

A homogeneous polynomial disappears in the associated graded quotient by `(H)`
exactly when it is divisible by the highest component of `H`. The statement is
expressed in terms of representatives of lower weight; it thus supplies the
kernel computation independently of a particular associated-graded construction.
-/

namespace StableCoordinate
namespace WeightedInitial

open MvPolynomial

variable {σ K : Type*} [CommRing K] [IsDomain K]

omit [IsDomain K] in
/--
@isnad1 id=bounded.1h5v.s5.b46af5ad9b52 from=translated src=- shape=fddd7e89 vocab=107ed6b3
-/
lemma bounded_of_homogeneous {w : σ → ℤ} {p : MvPolynomial σ K} {d : ℤ}
    (hp : IsWeightedHomogeneous w p d) : Bounded w p d :=
  fun _ hm => (hp hm).le

omit [IsDomain K] in
/--
@isnad1 id=eq.2h6v.s8.66ea6d9dae82 from=translated src=- shape=b2df5d8e vocab=aaf628ec
-/
lemma top_sub_lower {w : σ → ℤ} {p r : MvPolynomial σ K} {d : ℤ}
    (hp : IsWeightedHomogeneous w p d) (hr : Bounded w r (d - 1)) :
    weightedHomogeneousComponent w d (p - r) = p := by
  rw [map_sub, weightedHomogeneousComponent_eq_self hp,
    component_eq_zero_of_bounded hr (by omega), sub_zero]

end WeightedInitial
end StableCoordinate

end OAI
