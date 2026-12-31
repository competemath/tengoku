import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.Definitions
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.AffineGeometry
import Tengoku

namespace OAI

/-!
# Schemes of the complex hypersurface fibers

An algebraic isomorphism of fiber coordinate rings induces an isomorphism of
affine schemes over `Spec ℂ`. Nonrectifiability excludes every ambient scheme
automorphism over the complex base, for each complex parameter.
-/

noncomputable section

namespace StableCoordinate
namespace GeometricInterpretation

open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped AlgebraicGeometry

/-- The complex affine four-space in its standard spectrum presentation.-/
abbrev Ambient := Spec (CommRingCat.of (R 4))

/-- The fiber as a scheme, with its full coordinate-ring structure.-/
abbrev Fiber (t : ℂ) := Spec (CommRingCat.of (FiberRing t))

/-- The actual closed immersion defined by `f - t`.-/
def fiberEmbedding (t : ℂ) : Fiber t ⟶ Ambient :=
  AffineGeometry.quotientEmbedding (fiberIdeal t)

/-- Standard identification of the ambient spectrum with affine four-space.-/
def ambientAffineSpaceIso :
    Ambient ≅ AffineSpace (Fin 4) (Spec (CommRingCat.of ℂ)) :=
  AffineGeometry.affineSpaceIsoOfAlgEquiv (AlgEquiv.refl : R 4 ≃ₐ[ℂ] R 4)

/-- The coordinate hyperplane's defining ideal.-/
def hyperplaneIdeal : Ideal (R 4) := Ideal.span {X 0}

/--
@isnad1 id=isprime.0h0v.s5.14fdf58bf26f from=translated src=- shape=06f63001 vocab=dbc36c75
-/
theorem hyperplaneIdeal_isPrime : hyperplaneIdeal.IsPrime := by
  apply (Ideal.span_singleton_prime (X_ne_zero (0 : Fin 4))).mpr
  exact prime_X

/-- The fiber algebra condition proves its defining ideal is prime; this is not
an additional hypothesis about the source polynomial.
@isnad1 id=isprime.1h1v.s5.dce83748d045 from=translated src=- shape=70f620e0 vocab=c8a9e13f
-/
theorem fiberIdeal_isPrime_of_affineFiber (t : ℂ) (h : IsAffineThreeSpaceFiber t) :
    (fiberIdeal t).IsPrime := by
  obtain ⟨e⟩ := h
  let : IsDomain (FiberRing t) := Function.Injective.isDomain e e.injective
  exact (Ideal.Quotient.isDomain_iff_prime (fiberIdeal t)).mp inferInstance

/-- Geometric rectifiability of the embedded image by an arbitrary ambient
scheme automorphism over the complex base scheme.-/
def IsSchemeRectifiableFiber (t : ℂ) : Prop :=
  ∃ e : Ambient ≅ Ambient,
    (e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (R 4))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (R 4)))) ∧
    e.hom '' Set.range (fiberEmbedding t) =
      PrimeSpectrum.zeroLocus (hyperplaneIdeal : Set (R 4))

/-- The fiber condition produces an isomorphism with affine three-space in the
category of schemes **over** `Spec ℂ`, not only an equivalence of sets.
@isnad1 id=nonempty.1h1v.s7.6de664f97aca from=translated src=- shape=adfc2f31 vocab=7301d380
-/
theorem affineFiber_gives_schemeIso (t : ℂ) (h : IsAffineThreeSpaceFiber t) :
    Nonempty (AffineGeometry.algebraSpec ℂ (FiberRing t) ≅
      Over.mk (AffineSpace (Fin 3) (Spec (CommRingCat.of ℂ)) ↘
        Spec (CommRingCat.of ℂ))) := by
  obtain ⟨e⟩ := h
  exact ⟨AffineGeometry.affineSpaceOverIsoOfAlgEquiv e⟩

end GeometricInterpretation
end StableCoordinate

end

end OAI
