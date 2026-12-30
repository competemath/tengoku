import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.FrameScaling
import Tengoku

namespace OAI

/-!
# Ordinary-polynomial adapters for normalized determinant lifts

The additive-coaction interface uses ordinary and iterated `Polynomial`, while
multivariate frames are convenient for the underlying unit rigidity argument.
These adapters give the same normalization and uniqueness directly for the
coaction parameter type, without changing variables through an equivalence.
-/

namespace StableCoordinate.FrameLift

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Units of an ordinary polynomial ring over a reduced ring are constant.
@isnad1 id=eq.1h2v.s7.31520f6dfc26 from=translated src=- shape=a75a1fcf vocab=dbe18ae8
-/
theorem univariate_unit_eq_C_constantCoeff [IsReduced R]
    {p : Polynomial R} (hp : IsUnit p) :
    p = Polynomial.C (Polynomial.constantCoeff p) := by
  have hd : p.natDegree = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hpos
    exact Polynomial.not_isUnit_of_natDegree_pos_of_isReduced p hpos hp
  exact Polynomial.eq_C_of_natDegree_eq_zero hd

/-- Normalize an ordinary-polynomial frame to a prescribed initial frame.-/
noncomputable def normalizePolynomialFrame (F : Frame (Polynomial R)) (G : Frame R)
    (h : SameBase (F.map Polynomial.constantCoeff) G) : Frame (Polynomial R) :=
  F.scale (Units.map Polynomial.C.toMonoidHom (comparisonUnit h))

/-- Ordinary-polynomial normalization does not change the base-coordinate family.
@isnad1 id=samebase.1h3v.s6.e747a3cd0f50 from=translated src=- shape=e5abf126 vocab=d57204d1
-/
theorem normalizePolynomialFrame_sameBase (F : Frame (Polynomial R)) (G : Frame R)
    (h : SameBase (F.map Polynomial.constantCoeff) G) :
    SameBase (normalizePolynomialFrame F G h) F :=
  F.scale_sameBase _

/-- The normalized ordinary-polynomial frame starts at exactly the chosen frame.
@isnad1 id=eq.1h3v.s6.4cf4e550298d from=translated src=- shape=93ce1040 vocab=d57204d1
-/
@[simp]
theorem normalizePolynomialFrame_at_zero (F : Frame (Polynomial R)) (G : Frame R)
    (h : SameBase (F.map Polynomial.constantCoeff) G) :
    (normalizePolynomialFrame F G h).map Polynomial.constantCoeff = G := by
  rw [normalizePolynomialFrame, Frame.map_scale]
  have hu : Units.map Polynomial.constantCoeff.toMonoidHom
      (Units.map (Polynomial.C : R →+* Polynomial R).toMonoidHom (comparisonUnit h)) =
      comparisonUnit h := by
    apply Units.ext
    simp
  rw [hu, scale_comparison h]

/-- Ordinary-polynomial coefficient specialization commutes with a ring map.
@isnad1 id=eq.0h4v.s7.01fdb3ae58bb from=translated src=- shape=e5a4ff5c vocab=08963e8c
-/
theorem Frame.specializePolynomial_map (F : Frame (Polynomial R)) (θ : R →+* S) :
    (F.map (Polynomial.mapRingHom θ)).map Polynomial.constantCoeff =
      (F.map Polynomial.constantCoeff).map θ := by
  apply Frame.ext <;> simp [Frame.map]

/-- Ordinary-polynomial covariance under a normalized fiber scaling.
@isnad1 id=eq.3h5v.s9.775169e5fbad from=translated src=- shape=cf67a140 vocab=47a246ae
-/
theorem normalized_univariate_lift_scaling_equivariance [IsReduced R]
    (F : Frame (Polynomial R)) (F₀ : Frame R)
    (hzero : F.map Polynomial.constantCoeff = F₀)
    (θ : R →+* R) (u : Rˣ)
    (href : F₀.map θ = F₀.scale u)
    (hbase : SameBase (F.map (Polynomial.mapRingHom θ)) F) :
    F.map (Polynomial.mapRingHom θ) =
      F.scale (Units.map (Polynomial.C : R →+* Polynomial R).toMonoidHom u) := by
  apply normalized_univariate_unique
  · exact sameBase_trans hbase (sameBase_symm (F.scale_sameBase _))
  · rw [Frame.specializePolynomial_map, hzero, href, Frame.map_scale, hzero]
    congr 1
    apply Units.ext
    simp

end StableCoordinate.FrameLift

end OAI
