import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.FactorialClosure
import Tengoku

namespace OAI

/-!
# Polynomial exponentials of locally nilpotent derivations

The exponential of a locally nilpotent derivation in characteristic zero is
an actual polynomial algebra homomorphism, not a formal power series.  This
is the forward algebraic interface for the additive-action step in Section 4.
-/

noncomputable section

namespace StableCoordinate.LNDExponential

open Function Polynomial Finset

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- The factorially divided `n`th iterate of a derivation.-/
def dividedIterate (D : Derivation k A A) (a : A) (n : ℕ) : A :=
  ((n.factorial : k)⁻¹) • (D : A → A)^[n] a

/--
@isnad1 id=finite.1h4v.s6.b7a678b93ccc from=translated src=- shape=edec9c6d vocab=419527df
-/
lemma dividedIterate_finiteSupport (D : Derivation k A A)
    (hD : IsLocallyNilpotent D) (a : A) :
    (Function.support (dividedIterate D a)).Finite := by
  obtain ⟨N, hN⟩ := hD a
  apply (Set.finite_Iio N).subset
  intro n hn
  by_contra h
  have hz := derivation_iterate_eq_zero_of_le D hN (Nat.le_of_not_gt h)
  exact hn (by simp [dividedIterate, hz])

/-- A finite-support construction of `exp(T D)(a)`.-/
def polynomial (D : Derivation k A A) (hD : IsLocallyNilpotent D) (a : A) : A[X] :=
  id (AddMonoidAlgebra.ofCoeff
    (Finsupp.ofSupportFinite (dividedIterate D a) (dividedIterate_finiteSupport D hD a)))

/--
@isnad1 id=eq.1h5v.s8.53b0859b18b2 from=translated src=- shape=be5bd6ab vocab=8c7fb8ca
-/
@[simp]
lemma coeff_polynomial (D : Derivation k A A) (hD : IsLocallyNilpotent D)
    (a : A) (n : ℕ) :
    (polynomial D hD a).coeff n = ((n.factorial : k)⁻¹) • (D : A → A)^[n] a := rfl

/--
@isnad1 id=eq.0h6v.s8.75137521e8f2 from=translated src=- shape=938c2ee4 vocab=5d83a4d2
-/
lemma iterate_add (D : Derivation k A A) (n : ℕ) (a b : A) :
    (D : A → A)^[n] (a + b) = (D : A → A)^[n] a + (D : A → A)^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

/--
@isnad1 id=eq.0h6v.s8.425c578afde6 from=translated src=- shape=9086fa70 vocab=3d30ad00
-/
lemma iterate_smul (D : Derivation k A A) (n : ℕ) (c : k) (a : A) :
    (D : A → A)^[n] (c • a) = c • (D : A → A)^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, Derivation.map_smul]

/--
@isnad1 id=eq.1h5v.s7.35c72e6d750f from=translated src=- shape=d64c4eac vocab=40022d94
-/
lemma polynomial_add (D : Derivation k A A) (hD : IsLocallyNilpotent D) (a b : A) :
    polynomial D hD (a + b) = polynomial D hD a + polynomial D hD b := by
  ext n
  simp [smul_add]

/--
@isnad1 id=eq.1h5v.s7.28136a2a7cdd from=translated src=- shape=ef1c8b3c vocab=d06416b5
-/
lemma polynomial_smul (D : Derivation k A A) (hD : IsLocallyNilpotent D)
    (c : k) (a : A) : polynomial D hD (c • a) = c • polynomial D hD a := by
  ext n
  rw [coeff_polynomial, AddMonoidAlgebra.coeff_smul_apply, coeff_polynomial, iterate_smul, smul_comm]

/--
@isnad1 id=eq.1h3v.s7.d9903eb99c0d from=translated src=- shape=9bb5149f vocab=554ac4d5
-/
lemma polynomial_one (D : Derivation k A A) (hD : IsLocallyNilpotent D) :
    polynomial D hD 1 = 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have hzero : (D : A → A)^[n + 1] 1 = 0 :=
      derivation_iterate_eq_zero_of_le D (m := 1) (by simp) (by omega)
    simp [hzero, Polynomial.coeff_one]

variable [CharZero k]

/--
@isnad1 id=eq.0h3v.s7.25e8afe682e0 from=translated src=- shape=b8f4ead2 vocab=63f48c26
-/
lemma inverse_factorial_mul_choose (i j : ℕ) :
    ((i + j).factorial : k)⁻¹ * ((i + j).choose i : k) =
      (i.factorial : k)⁻¹ * (j.factorial : k)⁻¹ := by
  rw [Nat.cast_add_choose]
  have hi : (i.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hj : (j.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hij : ((i+j).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

end StableCoordinate.LNDExponential

end

end OAI
