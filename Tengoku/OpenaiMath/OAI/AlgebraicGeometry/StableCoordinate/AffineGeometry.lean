import Tengoku

namespace OAI

/-!
# Scheme-theoretic meaning of the coordinate-ring formulation

An algebra equivalence with a polynomial ring yields an isomorphism to affine
space **over the coefficient field**. The quotient presentation also supplies a
closed immersion, so neither assertion is encoded by a bare bijection of points.
-/

noncomputable section

namespace StableCoordinate
namespace AffineGeometry

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
variable [Algebra k A] [Algebra k B]

/-- The spectrum of a `k`-algebra, viewed as a scheme over `Spec k`.-/
def algebraSpec (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] :
    Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))

/-- Contravariance takes an algebra equivalence to an actual scheme isomorphism.-/
def specIsoOfAlgEquiv (e : A ≃ₐ[k] B) :
    Spec (CommRingCat.of B) ≅ Spec (CommRingCat.of A) :=
  Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op

/-- This scheme isomorphism respects the coefficient base scheme.
@isnad1 id=eq.0h4v.s7.a6e8e4791a2b from=translated src=- shape=756f34ed vocab=0a57b5ce
-/
theorem specIsoOfAlgEquiv_hom_over (e : A ≃ₐ[k] B) :
    (specIsoOfAlgEquiv e).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) =
      Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
  change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  congr 1
  ext r
  exact e.commutes r

/-- The stronger isomorphism in the category of schemes over `Spec k`.-/
def algebraSpecIso (e : A ≃ₐ[k] B) : algebraSpec k B ≅ algebraSpec k A :=
  Over.isoMk (specIsoOfAlgEquiv e) (specIsoOfAlgEquiv_hom_over e)

/-- Full faithfulness of `Spec` recovers the ring map from every affine scheme isomorphism.-/
def ringEquivOfSpecIso
    (e : Spec (CommRingCat.of B) ≅ Spec (CommRingCat.of A)) : A ≃+* B :=
  (Scheme.Spec.preimageIso e).unop.commRingCatIsoToRingEquiv

/-- The recovered ring equivalence is exactly the pullback of the original morphism.
@isnad1 id=eq.0h4v.s8.0a0f8a920944 from=translated src=- shape=ea2a7404 vocab=82864a94
-/
theorem ringEquivOfSpecIso_apply
    (e : Spec (CommRingCat.of B) ≅ Spec (CommRingCat.of A)) (a : A) :
    ringEquivOfSpecIso e a = Spec.preimage e.hom a := rfl

/-- A polynomial-ring algebra presentation gives affine space as a scheme,
not just its underlying collection of rational points.-/
def affineSpaceIsoOfAlgEquiv {σ : Type u} (e : A ≃ₐ[k] MvPolynomial σ k) :
    Spec (CommRingCat.of A) ≅ AffineSpace σ (Spec (CommRingCat.of k)) :=
  specIsoOfAlgEquiv e.symm ≪≫ (AffineSpace.SpecIso σ (CommRingCat.of k)).symm

/-- The polynomial presentation isomorphism is an isomorphism over `Spec k`.
@isnad1 id=eq.0h4v.s8.8b4e6870ddb2 from=translated src=- shape=6bda38f3 vocab=020922db
-/
theorem affineSpaceIsoOfAlgEquiv_hom_over {σ : Type u}
    (e : A ≃ₐ[k] MvPolynomial σ k) :
    (affineSpaceIsoOfAlgEquiv e).hom ≫
      (AffineSpace σ (Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
  simp only [affineSpaceIsoOfAlgEquiv, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    AffineSpace.SpecIso_inv_over]
  exact specIsoOfAlgEquiv_hom_over e.symm

/-- Scheme-over-base version of polynomial-ring coordinates.-/
def affineSpaceOverIsoOfAlgEquiv {σ : Type u}
    (e : A ≃ₐ[k] MvPolynomial σ k) :
    algebraSpec k A ≅ Over.mk
      (AffineSpace σ (Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k)) :=
  Over.isoMk (affineSpaceIsoOfAlgEquiv e) (affineSpaceIsoOfAlgEquiv_hom_over e)

/-- The natural map from the spectrum of a quotient into the ambient affine scheme.-/
def quotientEmbedding (I : Ideal A) :
    Spec (CommRingCat.of (A ⧸ I)) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))

/-- The embedded image is exactly the closed subset defined by the ideal.
@isnad1 id=eq.0h2v.s8.96d5ddf3990b from=translated src=- shape=c2cfc3c0 vocab=21360929
-/
theorem quotientEmbedding_range (I : Ideal A) :
    Set.range (quotientEmbedding I) = PrimeSpectrum.zeroLocus (I : Set A) := by
  change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) = _
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective]
  simp

/-- In particular every algebra equivalence of a hypersurface coordinate ring
with a polynomial algebra gives the required affine-space isomorphism.-/
def hypersurfaceIsoOfAlgEquiv {σ τ : Type u}
    (p : MvPolynomial σ k)
    (e : (MvPolynomial σ k ⧸ Ideal.span {p}) ≃ₐ[k] MvPolynomial τ k) :
    Spec (CommRingCat.of (MvPolynomial σ k ⧸ Ideal.span {p})) ≅
      AffineSpace τ (Spec (CommRingCat.of k)) :=
  affineSpaceIsoOfAlgEquiv e

end AffineGeometry
end StableCoordinate

end

end OAI
