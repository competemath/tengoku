import Tengoku

namespace OAI

/-!
# Picard triviality for the factorial affine charts

Algebraic support for `bun:homotopy` in §4 of the source.  Over a GCD domain,
all invertible modules are trivial; in particular this applies to the UFD
localizations in the two charts and their polynomial extensions.

The statements below concern **invertible modules**, not just bijections of
underlying sets.  Invertible modules correspond to line bundles on an affine scheme.
-/

namespace StableCoordinate.PicardSupport

/-- An invertible module over a GCD domain admits a linear trivialization.
There is no Noetherian hypothesis: Mathlib's class-group theorem is stronger
than the particular source input.
@isnad1 id=nonempty.0h2v.s6.3c5c5158d31d from=translated src=- shape=b3149ec8 vocab=84a6d332
-/
theorem invertibleModule_trivial_of_gcd
    (A M : Type*) [CommRing A] [IsDomain A] [IsGCDMonoid A]
    [AddCommGroup M] [Module A M] [Module.Invertible A M] :
    Nonempty (M ≃ₗ[A] A) :=
  CommRing.Pic.mk_eq_one_iff.mp (Subsingleton.elim _ _)

/-- Triviality survives localization of a UFD at non-zero-divisors.
@isnad1 id=nonempty.1h4v.s7.ee7b95bb991b from=translated src=- shape=2940225f vocab=d10fcd41
-/
theorem invertibleModule_trivial_of_localization
    (A B M : Type*) [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing B] [Algebra A B] (S : Submonoid A) [IsLocalization S B]
    (hS : S ≤ nonZeroDivisors A)
    [AddCommGroup M] [Module B M] [Module.Invertible B M] :
    Nonempty (M ≃ₗ[B] B) := by
  let : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hS
  let : UniqueFactorizationMonoid B := UniqueFactorizationMonoid.of_isLocalization S B
  exact invertibleModule_trivial_of_gcd B M

/-- In particular, every invertible module on a principal localization of a
UFD at a nonzero element is trivial.
@isnad1 id=nonempty.1h4v.s7.48a03b1d236f from=translated src=- shape=cf261b98 vocab=cb520e46
-/
theorem invertibleModule_trivial_of_away
    (A B M : Type*) [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing B] [Algebra A B] (a : A) [IsLocalization.Away a B] (ha : a ≠ 0)
    [AddCommGroup M] [Module B M] [Module.Invertible B M] :
    Nonempty (M ≃ₗ[B] B) :=
  invertibleModule_trivial_of_localization A B M (Submonoid.powers a)
    (powers_le_nonZeroDivisors_of_noZeroDivisors ha)

/-- The affine-line parameter used in the action-lift argument preserves
triviality of invertible modules on a factorial affine chart.
@isnad1 id=nonempty.0h2v.s7.f7056ae9ef25 from=translated src=- shape=f7de1dd4 vocab=87bf9602
-/
theorem invertibleModule_polynomial_trivial
    (A M : Type*) [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [AddCommGroup M] [Module (Polynomial A) M] [Module.Invertible (Polynomial A) M] :
    Nonempty (M ≃ₗ[(Polynomial A)] (Polynomial A)) :=
  invertibleModule_trivial_of_gcd (Polynomial A) M

/-- Combined version for a principal affine chart and its affine-line extension.
@isnad1 id=nonempty.1h4v.s7.ed5972835211 from=translated src=- shape=b54bcf0e vocab=ad5588b8
-/
theorem invertibleModule_away_polynomial_trivial
    (A B M : Type*) [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing B] [Algebra A B] (a : A) [IsLocalization.Away a B] (ha : a ≠ 0)
    [AddCommGroup M] [Module (Polynomial B) M] [Module.Invertible (Polynomial B) M] :
    Nonempty (M ≃ₗ[(Polynomial B)] (Polynomial B)) := by
  let : IsDomain B := IsLocalization.Away.isDomain B ha
  let : UniqueFactorizationMonoid B :=
    UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers a) B
  exact invertibleModule_polynomial_trivial B M

end StableCoordinate.PicardSupport

end OAI
