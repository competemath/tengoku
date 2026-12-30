import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.CoactionLND

namespace OAI

/-!
# Polynomial additive actions: invariants and scalar automorphisms

Additional interfaces for the genuine two-parameter polynomial coaction from
`CoactionLND`: coefficient-law construction, scalar specializations as algebra
automorphisms, pointwise invariants, and characteristic-zero uniqueness.
-/

noncomputable section
namespace StableCoordinate.CoactionLND.PolynomialAdditiveAction
open Polynomial
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Construct an additive algebraic action from the coefficient identities of
the actual two-parameter additive group law.-/
def ofCoeffLaw (φ : A →ₐ[k] A[X])
    (hzero : ∀ a, (φ a).coeff 0 = a)
    (hadd : ∀ a m n, (φ ((φ a).coeff n)).coeff m =
      (m + n).choose m • (φ a).coeff (m + n)) : PolynomialAdditiveAction k A where
  toAlgHom := φ
  identity := hzero
  coassoc a := by
    ext n m
    rw [coeff_map, coeff_universal_translate, hasseDeriv_coeff]
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      Nat.choose_symm_add, nsmul_eq_mul] using hadd a m n

section Specialization

/-- Evaluate the additive action at a scalar parameter.-/
noncomputable def specialize (ρ : PolynomialAdditiveAction k A) (t : k) : A →ₐ[k] A :=
  (Polynomial.eval₂AlgHom (AlgHom.id k A) (algebraMap k A t)
    (fun _ => Commute.all _ _)).comp ρ.toAlgHom

/--
@isnad1 id=eq.0h5v.s7.e553cfb30c0a from=translated src=- shape=2b101b56 vocab=31f94ac1
-/
@[simp] theorem specialize_apply (ρ : PolynomialAdditiveAction k A) (t : k) (a : A) :
    ρ.specialize t a = (ρ.toAlgHom a).eval (algebraMap k A t) := by
  simp [specialize, Polynomial.eval₂AlgHom_apply]

/-- Applying a scalar specialization to coefficients translates the action
parameter by that scalar.
@isnad1 id=eq.0h5v.s9.f72152a00e91 from=translated src=- shape=ce6df6a0 vocab=1c115290
-/
theorem map_specialize (ρ : PolynomialAdditiveAction k A) (t : k) (a : A) :
    (ρ.toAlgHom a).map (ρ.specialize t).toRingHom =
      taylor (algebraMap k A t) (ρ.toAlgHom a) := by
  have he : (Polynomial.evalRingHom (algebraMap k A t)).comp
      ρ.toAlgHom.toRingHom = (ρ.specialize t).toRingHom := by
    ext b
    simp [specialize_apply]
  have hc : (Polynomial.evalRingHom (algebraMap k A t)).comp
      (C : A →+* A[X]) = RingHom.id A := by
    ext b
    simp
  have h := congrArg (Polynomial.map (Polynomial.evalRingHom (algebraMap k A t)))
    (ρ.coassoc a)
  simpa only [map_map, he, map_taylor, coe_evalRingHom, eval_X, hc, map_id] using h

/--
@isnad1 id=eq.0h4v.s6.607089a98290 from=translated src=- shape=9043f204 vocab=9ce170f3
-/
@[simp] theorem specialize_zero (ρ : PolynomialAdditiveAction k A) (a : A) :
    ρ.specialize 0 a = a := by
  simp [specialize_apply, ← coeff_zero_eq_eval_zero, ρ.identity]

/-- The two-parameter polynomial group law specializes to the group law on
algebra automorphisms.
@isnad1 id=eq.0h6v.s7.bae1f26bc966 from=translated src=- shape=94937d4c vocab=1c79922c
-/
theorem specialize_add (ρ : PolynomialAdditiveAction k A) (s t : k) (a : A) :
    ρ.specialize s (ρ.specialize t a) = ρ.specialize (s + t) a := by
  have h := Polynomial.eval_map_apply (ρ.specialize s).toRingHom
    (p := ρ.toAlgHom a) (algebraMap k A t)
  rw [ρ.map_specialize, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    AlgHom.commutes, taylor_eval] at h
  simpa only [specialize_apply, map_add, add_comm] using h.symm

/-- An algebraic additive coaction gives genuine algebra automorphisms at
all scalar parameters, with inverse parameter `-t`.-/
noncomputable def specializeEquiv (ρ : PolynomialAdditiveAction k A) (t : k) : A ≃ₐ[k] A :=
  AlgEquiv.ofAlgHom (ρ.specialize t) (ρ.specialize (-t))
    (by
      ext a
      change ρ.specialize t (ρ.specialize (-t) a) = a
      rw [ρ.specialize_add, add_neg_cancel, ρ.specialize_zero])
    (by
      ext a
      change ρ.specialize (-t) (ρ.specialize t a) = a
      rw [ρ.specialize_add, neg_add_cancel, ρ.specialize_zero])

/--
@isnad1 id=eq.0h5v.s7.daf8fa60d727 from=translated src=- shape=0ed7b16c vocab=a8023a76
-/
@[simp] theorem specializeEquiv_apply (ρ : PolynomialAdditiveAction k A) (t : k) (a : A) :
    ρ.specializeEquiv t a = ρ.specialize t a := rfl

end Specialization

section Invariants

variable [IsDomain A] [CharZero A]

end Invariants

end StableCoordinate.CoactionLND.PolynomialAdditiveAction

end

end OAI
