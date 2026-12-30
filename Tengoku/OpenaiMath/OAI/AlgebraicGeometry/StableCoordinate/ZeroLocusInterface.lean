import Tengoku

namespace OAI

/-!
# Complex zero loci and ideal transport

This module supplies the geometric interface needed when an ambient polynomial
isomorphism is described on complex points.  Polynomial substitutions induce
mutually inverse polynomial maps, not arbitrary set-theoretic bijections.
Hilbert's Nullstellensatz then recovers radical defining ideals from their
complex zero loci.  No conclusion about the manuscript's polynomial is assumed.
-/

noncomputable section

namespace StableCoordinate.ZeroLocusInterface

open MvPolynomial

variable {k σ : Type*} [Field k]

/-- The map on affine points contravariantly induced by a polynomial substitution.-/
def pointMap (φ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k)
    (x : σ → k) : σ → k :=
  fun i => aeval x (φ (X i))

/-- Substitution and evaluation commute, for every polynomial.
@isnad1 id=eq.0h5v.s9.30d1c4acbc8c from=translated src=- shape=5194743e vocab=a6feb561
-/
theorem aeval_pointMap (φ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k)
    (x : σ → k) (p : MvPolynomial σ k) :
    aeval (pointMap φ x) p = aeval x (φ p) := by
  have h : aeval (pointMap φ x) = (aeval x).comp φ := by
    ext i
    simp [pointMap]
  exact AlgHom.congr_fun h p

/--
@isnad1 id=eq.0h3v.s6.b45a915aa4cf from=translated src=- shape=19d7081e vocab=96dddd78
-/
@[simp]
theorem pointMap_id (x : σ → k) :
    pointMap (AlgHom.id k (MvPolynomial σ k)) x = x := by
  funext i
  simp [pointMap]

/-- Composition reverses because coordinate-ring homomorphisms are pullbacks.
@isnad1 id=eq.0h5v.s8.325b84fe7f8d from=translated src=- shape=f181029c vocab=41eea691
-/
theorem pointMap_comp (φ ψ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k)
    (x : σ → k) :
    pointMap (φ.comp ψ) x = pointMap ψ (pointMap φ x) := by
  funext i
  simp [pointMap, aeval_pointMap]

/-- A polynomial algebra automorphism induces an affine-space automorphism on
points; both directions are explicitly given by polynomial evaluation.-/
def pointEquiv (e : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) :
    (σ → k) ≃ (σ → k) where
  toFun := pointMap e.toAlgHom
  invFun := pointMap e.symm.toAlgHom
  left_inv x := by
    funext i
    change aeval (pointMap e.toAlgHom x) (e.symm (X i)) = x i
    rw [aeval_pointMap]
    simp
  right_inv x := by
    funext i
    change aeval (pointMap e.symm.toAlgHom x) (e (X i)) = x i
    rw [aeval_pointMap]
    simp

/--
@isnad1 id=eq.0h4v.s8.caaa19761816 from=translated src=- shape=8ed6222e vocab=5dec46a5
-/
@[simp]
theorem pointEquiv_apply (e : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k)
    (x : σ → k) : pointEquiv e x = pointMap e.toAlgHom x := rfl

variable [IsAlgClosed k] [Finite σ]

/-- Over an algebraically closed field, radical ideals are determined by their
sets of rational points.  The finite-variable hypothesis is essential.
@isnad1 id=eq.3h4v.s7.4211aa73ec5f from=translated src=- shape=5d2f6cb7 vocab=ed688638
-/
theorem radical_ideal_eq_of_zeroLocus_eq
    {I J : Ideal (MvPolynomial σ k)} (hI : I.IsRadical) (hJ : J.IsRadical)
    (h : zeroLocus k I = zeroLocus k J) : I = J := by
  calc
    I = vanishingIdeal k (zeroLocus k I) := by
      rw [vanishingIdeal_zeroLocus_eq_radical, hI.radical]
    _ = vanishingIdeal k (zeroLocus k J) := congrArg (vanishingIdeal k) h
    _ = J := by rw [vanishingIdeal_zeroLocus_eq_radical, hJ.radical]

omit [IsAlgClosed k] [Finite σ] in
/-- The zero locus of the principal fiber ideal is exactly the named fiber,
including the parameter value zero.
@isnad1 id=eq.0h4v.s8.1820a1fab6bb from=translated src=- shape=06f01751 vocab=c8a265cc
-/
theorem zeroLocus_fiber_ideal (p : MvPolynomial σ k) (t : k) :
    zeroLocus k (Ideal.span ({p - C t} : Set (MvPolynomial σ k))) =
      {x : σ → k | aeval x p = t} := by
  rw [zeroLocus_span]
  ext x
  simp [sub_eq_zero]

end StableCoordinate.ZeroLocusInterface

end

end OAI
