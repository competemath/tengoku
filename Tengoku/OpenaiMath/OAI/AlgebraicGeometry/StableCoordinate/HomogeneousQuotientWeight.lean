import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.LaurentWeightObstruction

namespace OAI

/-!
# An integral weight coaction on a homogeneous principal quotient

This construction supplies the fiber-weight action for the actual
presentation `k[a,d,b,c,u]/(ac-bd-1)`.  It works for an arbitrary
weighted-homogeneous principal relation and uses genuine quotient algebra
homomorphisms.  Its hypotheses are construction data, not assumptions added
to the principal package.
-/

namespace StableCoordinate
namespace HomogeneousQuotientWeight

open MvPolynomial
open scoped LaurentPolynomial

noncomputable section

variable {k σ : Type*} [CommRing k]

/-- The principal quotient determined by a relation.-/
abbrev QuotientRing (H : MvPolynomial σ k) :=
  MvPolynomial σ k ⧸ Ideal.span ({H} : Set (MvPolynomial σ k))

/-- The coordinate images in a principal quotient.-/
def generator (H : MvPolynomial σ k) (i : σ) : QuotientRing H :=
  Ideal.Quotient.mk _ (X i)

/--
@isnad1 id=eq.0h4v.s10.9fd337c0910c from=translated src=- shape=bd5035b7 vocab=94f5fbb2
-/
@[simp]
theorem aeval_variable (H : MvPolynomial σ k) (p : MvPolynomial σ k) :
    aeval (generator H) p = (Ideal.Quotient.mkₐ k _ :
      MvPolynomial σ k →ₐ[k] QuotientRing H) p := by
  have h : aeval (generator H) = (Ideal.Quotient.mkₐ k _ :
      MvPolynomial σ k →ₐ[k] QuotientRing H) := by
    ext i
    simp [generator]
  exact congrArg (fun f => f p) h

/--
@isnad1 id=eq.0h3v.s10.128d18957212 from=translated src=- shape=7c1c0786 vocab=4b429371
-/
@[simp]
theorem defining_relation_zero (H : MvPolynomial σ k) :
    (Ideal.Quotient.mkₐ k _ : MvPolynomial σ k →ₐ[k] QuotientRing H) H = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Set.mem_singleton H)

/-- Weighted evaluation annihilates a weighted-homogeneous defining relation.
@isnad1 id=eq.1h5v.s10.4e0079141c1a from=translated src=- shape=8d8d2408 vocab=8cbd696b
-/
theorem weightedEval_relation_zero (w : σ → ℤ) (H : MvPolynomial σ k) {n : ℤ}
    (hH : H.IsWeightedHomogeneous w n) :
    LaurentWeightObstruction.weightedEval w (generator H) H = 0 := by
  rw [LaurentWeightObstruction.weightedEval_of_homogeneous w (generator H) hH]
  simp

/-- The Laurent weight coaction on the principal quotient by a homogeneous relation.-/
def coaction (w : σ → ℤ) (H : MvPolynomial σ k) {n : ℤ}
    (hH : H.IsWeightedHomogeneous w n) :
    QuotientRing H →ₐ[k] LaurentPolynomial (QuotientRing H) :=
  Ideal.Quotient.liftₐ _ (LaurentWeightObstruction.weightedEval w (generator H))
    (by
      intro p hp
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      rw [map_mul, weightedEval_relation_zero w H hH, zero_mul])

/--
@isnad1 id=eq.1h6v.s11.7fcee1eb2218 from=translated src=- shape=4d5aecb8 vocab=6f168caf
-/
@[simp]
theorem coaction_mk (w : σ → ℤ) (H : MvPolynomial σ k) {n : ℤ}
    (hH : H.IsWeightedHomogeneous w n) (p : MvPolynomial σ k) :
    coaction w H hH ((Ideal.Quotient.mkₐ k _ :
      MvPolynomial σ k →ₐ[k] QuotientRing H) p) =
      LaurentWeightObstruction.weightedEval w (generator H) p := rfl

/--
@isnad1 id=eq.1h6v.s10.a7a882e95bbd from=translated src=- shape=87c24574 vocab=ce4d7f16
-/
@[simp]
theorem coaction_variable (w : σ → ℤ) (H : MvPolynomial σ k) {n : ℤ}
    (hH : H.IsWeightedHomogeneous w n) (i : σ) :
    coaction w H hH (generator H i) =
      AddMonoidAlgebra.single (w i) (generator H i) := by
  change LaurentWeightObstruction.weightedEval w (generator H) (X i) = _
  simp [LaurentWeightObstruction.weightedEval]

/-- A homogeneous polynomial representative gives the expected weight
identity in the quotient algebra.
@isnad1 id=eq.2h7v.s11.a0a856fb8935 from=translated src=- shape=33d94a08 vocab=4453174f
-/
theorem coaction_mk_of_homogeneous (w : σ → ℤ) (H : MvPolynomial σ k) {n : ℤ}
    (hH : H.IsWeightedHomogeneous w n) {p : MvPolynomial σ k} {m : ℤ}
    (hp : p.IsWeightedHomogeneous w m) :
    coaction w H hH ((Ideal.Quotient.mkₐ k _ :
      MvPolynomial σ k →ₐ[k] QuotientRing H) p) =
      AddMonoidAlgebra.single m ((Ideal.Quotient.mkₐ k _ :
        MvPolynomial σ k →ₐ[k] QuotientRing H) p) := by
  rw [coaction_mk, LaurentWeightObstruction.weightedEval_of_homogeneous w (generator H) hp]
  simp

/-- Coefficients of the quotient coaction are the images of polynomial
weighted components.  In particular, component projection is independent
of the chosen representative.
@isnad1 id=eq.1h7v.s11.7aae4d728f2c from=translated src=- shape=353bb734 vocab=eef6385b
-/
theorem coeff_coaction_mk (w : σ → ℤ) (H : MvPolynomial σ k) {n : ℤ}
    (hH : H.IsWeightedHomogeneous w n) (p : MvPolynomial σ k) (m : ℤ) :
    (coaction w H hH ((Ideal.Quotient.mkₐ k _ :
      MvPolynomial σ k →ₐ[k] QuotientRing H) p)).coeff m =
      (Ideal.Quotient.mkₐ k _ : MvPolynomial σ k →ₐ[k] QuotientRing H)
        (weightedHomogeneousComponent w m p) := by
  rw [coaction_mk, LaurentWeightObstruction.coeff_weightedEval, aeval_variable]

/-- The image definition of a weight piece in a homogeneous principal quotient.-/
def piece (w : σ → ℤ) (H : MvPolynomial σ k) (m : ℤ) :
    Submodule k (QuotientRing H) :=
  (weightedHomogeneousSubmodule k w m).map
    (Ideal.Quotient.mkₐ k (Ideal.span ({H} : Set (MvPolynomial σ k)))).toLinearMap

/-- Any two polynomial weighted-component projections commute.
@isnad1 id=eq.0h7v.s10.25e7205fe058 from=translated src=- shape=995a30bb vocab=71964913
-/
theorem polynomial_components_commute (w₁ w₂ : σ → ℤ) (m₁ m₂ : ℤ)
    (p : MvPolynomial σ k) :
    weightedHomogeneousComponent w₁ m₁ (weightedHomogeneousComponent w₂ m₂ p) =
      weightedHomogeneousComponent w₂ m₂ (weightedHomogeneousComponent w₁ m₁ p) := by
  classical
  ext d
  simp only [coeff_weightedHomogeneousComponent]
  by_cases h₁ : Finsupp.weight w₁ d = m₁ <;>
    by_cases h₂ : Finsupp.weight w₂ d = m₂ <;> simp [h₁, h₂]

end
end HomogeneousQuotientWeight
end StableCoordinate

end OAI
