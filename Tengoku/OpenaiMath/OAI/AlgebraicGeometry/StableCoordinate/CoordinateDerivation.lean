import Tengoku

namespace OAI

/-!
# Derivations obtained from polynomial coordinate systems

The first step of §3 of the manuscript chooses a partial derivative in a
coordinate distinct from the distinguished coordinate and a positive-degree
invariant.  This file supplies the algebraic part of that choice: partial
derivatives of multivariate polynomials are locally nilpotent, and this
property, nonvanishing, and the values on coordinates transport through an
actual algebra equivalence.
-/

noncomputable section

namespace StableCoordinate.CoordinateDerivation

open MvPolynomial

section Partial

variable {k σ : Type*} [CommSemiring k]

/-- A coefficient vanishes once the number of differentiations exceeds the
available exponent in the chosen variable.
@isnad1 id=eq.1h6v.s8.7aac1e0beeb0 from=translated src=- shape=d2b20066 vocab=6bb050e2
-/
theorem coeff_iterate_pderiv_eq_zero (i : σ) (p : MvPolynomial σ k)
    (n : ℕ) (m : σ →₀ ℕ) (h : p.degreeOf i < m i + n) :
    (((pderiv i : Derivation k (MvPolynomial σ k)
      (MvPolynomial σ k)) : MvPolynomial σ k → MvPolynomial σ k)^[n] p).coeff m = 0 := by
  classical
  induction n generalizing m with
  | zero =>
      simp only [Nat.add_zero] at *
      by_contra hn
      exact (not_lt_of_ge (monomial_le_degreeOf i (mem_support_iff.mpr hn))) h
  | succ n ih =>
      rw [Function.iterate_succ_apply', coeff_pderiv]
      have hm : p.degreeOf i < (m + Finsupp.single i 1 : σ →₀ ℕ) i + n := by
        simpa only [add_apply, Finsupp.single_eq_same] using
          (show p.degreeOf i < m i + 1 + n by omega)
      rw [ih _ hm, zero_mul]

/-- Multivariate partial derivatives are pointwise locally nilpotent, over an
arbitrary commutative coefficient semiring.
@isnad1 id=ex.0h4v.s8.37bb41473344 from=translated src=- shape=ade53a28 vocab=7adf76e4
-/
theorem pderiv_locallyNilpotent (i : σ) (p : MvPolynomial σ k) :
    ∃ n : ℕ, (((pderiv i : Derivation k (MvPolynomial σ k)
      (MvPolynomial σ k)) : MvPolynomial σ k → MvPolynomial σ k)^[n]) p = 0 := by
  refine ⟨p.degreeOf i + 1, ?_⟩
  ext m
  simp only [AddMonoidAlgebra.coeff_zero]
  apply coeff_iterate_pderiv_eq_zero
  omega

end Partial

section Transport

variable {k A B : Type*} [CommSemiring k] [CommSemiring A] [CommSemiring B]
  [Algebra k A] [Algebra k B]

/-- Transport of a derivation through an algebra equivalence.-/
def transport (e : A ≃ₐ[k] B) (D : Derivation k A A) : Derivation k B B where
  toLinearMap := e.toLinearMap.comp (D.toLinearMap.comp e.symm.toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' a b := by
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul,
      Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, map_add,
      AlgEquiv.apply_symm_apply]

/--
@isnad1 id=eq.0h6v.s8.6187977ef8ae from=translated src=- shape=f18f58ca vocab=b1872acf
-/
@[simp] theorem transport_apply (e : A ≃ₐ[k] B) (D : Derivation k A A) (b : B) :
    transport e D b = e (D (e.symm b)) := rfl

/--
@isnad1 id=eq.0h6v.s8.45d87848b181 from=translated src=- shape=d43c5451 vocab=57af9eba
-/
@[simp] theorem transport_apply_image (e : A ≃ₐ[k] B) (D : Derivation k A A) (a : A) :
    transport e D (e a) = e (D a) := by simp

end Transport

section Coordinates

variable {k σ A : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A]

/-- Partial differentiation in a specified member of a polynomial coordinate
system, expressed intrinsically on the target algebra.-/
def coordinatePartial (e : MvPolynomial σ k ≃ₐ[k] A) (i : σ) : Derivation k A A :=
  transport e (pderiv i)

/--
@isnad1 id=eq.0h5v.s8.0bb38417dde7 from=translated src=- shape=cfefc498 vocab=e8565fdd
-/
@[simp] theorem coordinatePartial_self (e : MvPolynomial σ k ≃ₐ[k] A) (i : σ) :
    coordinatePartial e i (e (X i)) = 1 := by
  simp [coordinatePartial]

/--
@isnad1 id=eq.1h6v.s8.91d74cf09302 from=translated src=- shape=1b65b0bc vocab=e8565fdd
-/
@[simp] theorem coordinatePartial_other (e : MvPolynomial σ k ≃ₐ[k] A)
    {i j : σ} (h : j ≠ i) : coordinatePartial e i (e (X j)) = 0 := by
  simp [coordinatePartial, pderiv_X_of_ne h]

end Coordinates

end StableCoordinate.CoordinateDerivation

end

end OAI
