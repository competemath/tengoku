import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.DeterminantDomain
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.ObstructionDefinitions
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.DeterminantRing

namespace OAI

/-!
# Domain instances for the canonical obstruction rings

Transparent adapters from the concrete prime-polynomial proofs in
`DeterminantDomain` to the exact rings used by the filtration and bundle modules.
-/

namespace StableCoordinate.Obstruction

variable (k : Type*) [CommRing k] [IsDomain k] [UniqueFactorizationMonoid k]

/--
@isnad1 id=prime.0h1v.s6.c8b144d2f75c from=translated src=- shape=4dd0c10a vocab=e1b3606c
-/
theorem quadricRelation_prime : Prime (quadricRelation k) :=
  (DeterminantDomain.quadricRelation_irreducible k).prime

/--
@isnad1 id=prime.0h1v.s6.39518b48cee3 from=translated src=- shape=4dd0c10a vocab=34e98dec
-/
theorem determinantRelation_prime : Prime (determinantRelation k) :=
  (DeterminantDomain.determinantRelation_irreducible k).prime

end StableCoordinate.Obstruction

namespace StableCoordinate.DeterminantRing

variable (k : Type*) [CommRing k] [IsDomain k] [UniqueFactorizationMonoid k]

/--
@isnad1 id=prime.0h1v.s5.dc951e2d624a from=translated src=- shape=426cc398 vocab=d3a46aa5
-/
theorem relation_prime : Prime (relation k) :=
  (DeterminantDomain.determinantRelation_irreducible k).prime

end StableCoordinate.DeterminantRing

namespace StableCoordinate.Obstruction

open MvPolynomial

section Nonzero

variable (k : Type*) [CommRing k] [Nontrivial k]

/-- Every determinant variable has a nonzero image, witnessed by an explicit
matrix of determinant one.
@isnad1 id=ne.0h2v.s7.48a6442c4c10 from=translated src=- shape=3688e30e vocab=d97f5709
-/
theorem cX_ne_zero (i : Fin 5) : cX k i ≠ 0 := by
  let φ : DeterminantRing.C k →ₐ[k] k :=
    DeterminantRing.lift (k := k) (1 : k) 1 0 1 1 (by ring)
  let ψ : DeterminantRing.C k →ₐ[k] k :=
    DeterminantRing.lift (k := k) (1 : k) 0 1 1 1 (by ring)
  intro hz
  fin_cases i
  · have h := congrArg φ hz
    change φ (DeterminantRing.a k) = φ 0 at h
    simp [φ] at h
  · have h := congrArg φ hz
    change φ (DeterminantRing.d k) = φ 0 at h
    simp [φ] at h
  · have h := congrArg ψ hz
    change ψ (DeterminantRing.b k) = ψ 0 at h
    simp [ψ] at h
  · have h := congrArg φ hz
    change φ (DeterminantRing.c k) = φ 0 at h
    simp [φ] at h
  · have h := congrArg φ hz
    change φ (DeterminantRing.u k) = φ 0 at h
    simp [φ] at h

/-- The first factor of the auxiliary leading part of `v` is genuinely nonzero.
@isnad1 id=ne.0h1v.s8.c019cd35a094 from=translated src=- shape=1e127806 vocab=430af245
-/
theorem explicit_au_sub_d_ne_zero : cX k 0 * cX k 4 - cX k 1 ≠ 0 := by
  let φ : DeterminantRing.C k →ₐ[k] k :=
    DeterminantRing.lift (k := k) (1 : k) 0 0 1 1 (by ring)
  intro hz
  have h := congrArg φ hz
  change φ (DeterminantRing.a k * DeterminantRing.u k - DeterminantRing.d k) = φ 0 at h
  simp [φ] at h

/-- The second factor of the auxiliary leading part of `v` is genuinely nonzero.
@isnad1 id=ne.0h1v.s8.3b3b5d3cf93a from=translated src=- shape=1e127806 vocab=f6c17aae
-/
theorem explicit_au_add_d_ne_zero : cX k 0 * cX k 4 + cX k 1 ≠ 0 := by
  let φ : DeterminantRing.C k →ₐ[k] k :=
    DeterminantRing.lift (k := k) (1 : k) 0 0 1 1 (by ring)
  intro hz
  have h := congrArg φ hz
  change φ (DeterminantRing.a k * DeterminantRing.u k + DeterminantRing.d k) = φ 0 at h
  simp [φ] at h

/-- The principal generator of the extended obstruction ideal is nonzero.
@isnad1 id=ne.0h1v.s6.444e10438d5b from=translated src=- shape=37fa0090 vocab=602dd3b8
-/
theorem v_ne_zero : v k ≠ 0 := by
  let φ : DeterminantRing.C k →ₐ[k] k :=
    DeterminantRing.lift (k := k) (1 : k) 0 1 1 0 (by ring)
  have h : φ (DeterminantRing.a k ^ 3 * DeterminantRing.b k +
      DeterminantRing.a k ^ 2 * DeterminantRing.u k ^ 2 -
      DeterminantRing.d k ^ 2) = 1 := by
    simp [φ]
  change φ (v k) = 1 at h
  intro hz
  rw [hz] at h
  change φ (0 : DeterminantRing.C k) = 1 at h
  simp at h

end Nonzero

end StableCoordinate.Obstruction

end OAI
