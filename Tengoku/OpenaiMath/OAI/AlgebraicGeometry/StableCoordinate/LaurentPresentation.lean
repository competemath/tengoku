import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.ObstructionDefinitions
import Tengoku

/-! Tengoku repair: `value_x` ran out of heartbeats in the tree; `synthInstance.maxHeartbeats` is 160000 for it (was 20000). -/
/-! Tengoku repair: `value_y` ran out of heartbeats in the tree; `synthInstance.maxHeartbeats` is 160000 for it (was 20000). -/
/-! Tengoku repair: `value_z` ran out of heartbeats in the tree; `synthInstance.maxHeartbeats` is 160000 for it (was 20000). -/
/-! Tengoku repair: `laurentValues_relation` ran out of heartbeats in the tree; `synthInstance.maxHeartbeats` is 160000 for it (was 20000). -/

namespace OAI

/-!
# The localized graded presentation

This file constructs the actual algebra equivalence
`G[p⁻¹] ≃ₐ[k] (B k)[T;T⁻¹]` from Section 3.  No domain hypothesis is
needed for this explicit coordinate calculation.
-/

namespace StableCoordinate.LaurentPresentation
open MvPolynomial
open StableCoordinate.Obstruction

variable (k : Type*) [CommRing k]

noncomputable def xG : G k := gX k 1 ^ 2 - gX k 2 ^ 2 + gX k 0 * gX k 3
noncomputable def yG : G k := gX k 1 + xG k * (xG k + gX k 2 ^ 2)
noncomputable def zG : G k := gX k 1 * xG k + gX k 0 * gX k 4

private theorem quadric_identity {R : Type*} [CommRing R] (p s u F J : R) :
    let x := s ^ 2 - u ^ 2 + p * F
    let y := s + x * (x + u ^ 2)
    let z := s * x + p * J
    x * y - z * (z + 1) =
      p * (x ^ 2 * F - (1 + 2 * s * x) * J - p * J ^ 2) := by
  dsimp
  ring

 /--
 @isnad1 id=eq.0h1v.s8.db33b609c0dd from=translated src=- shape=22f485c4 vocab=7322bc68
 -/
 theorem quadricG : xG k * yG k - zG k * (zG k + 1) = 0 := by
  have h : xG k ^ 2 * gX k 3 - (1 + 2 * gX k 1 * xG k) * gX k 4 -
      gX k 0 * gX k 4 ^ 2 = 0 := by
    simpa [gX, Hstar, xP, xG, map_ofNat] using mk_Hstar k
  change (let x := gX k 1 ^ 2 - gX k 2 ^ 2 + gX k 0 * gX k 3
          let y := gX k 1 + x * (x + gX k 2 ^ 2)
          let z := gX k 1 * x + gX k 0 * gX k 4
          x * y - z * (z + 1)) = 0
  rw [quadric_identity]
  change gX k 0 * (xG k ^ 2 * gX k 3 - (1 + 2 * gX k 1 * xG k) * gX k 4 -
      gX k 0 * gX k 4 ^ 2) = 0
  rw [h, mul_zero]

/-- The source's degree-zero quadric algebra maps into its graded presentation.-/
noncomputable def baseMap : B k →ₐ[k] G k :=
  Ideal.Quotient.liftₐ (idealB k) (aeval ![xG k, yG k, zG k, gX k 2]) (by
    change Ideal.span {quadricRelation k} ≤ RingHom.ker
      (aeval ![xG k, yG k, zG k, gX k 2]).toRingHom
    apply Ideal.span_le.mpr
    rintro r (rfl : r = quadricRelation k)
    change (aeval ![xG k, yG k, zG k, gX k 2]) (quadricRelation k) = 0
    simpa [quadricRelation] using quadricG k)

/--
@isnad1 id=eq.0h2v.s9.a20e439b5efb from=translated src=- shape=fb1a40e6 vocab=f01bb294
-/
@[simp] theorem baseMap_bX (i : Fin 4) :
    baseMap k (bX k i) = ![xG k, yG k, zG k, gX k 2] i := by
  change (aeval ![xG k, yG k, zG k, gX k 2]) (X i) = _
  simp

/--
@isnad1 id=eq.0h1v.s9.373747f53fef from=translated src=- shape=8aa2f371 vocab=13e2eefb
-/
@[simp] theorem baseMap_sB : baseMap k (sB k) = gX k 1 := by
  simp [sB, yG]

/--
@isnad1 id=eq.0h1v.s9.5c7bd70cab8d from=translated src=- shape=cf4605cc vocab=3a9f2246
-/
@[simp] theorem baseMap_f0 : baseMap k (f0 k) = gX k 0 * gX k 3 := by
  simp [f0, xG]
  ring

/--
@isnad1 id=eq.0h1v.s9.8a099cf8e736 from=translated src=- shape=cf4605cc vocab=c59f0346
-/
@[simp] theorem baseMap_g0 : baseMap k (g0 k) = gX k 0 * gX k 4 := by
  simp [g0, zG]

abbrev Laurent := LaurentPolynomial (B k)
abbrev Localized := Localization.Away (gX k 0)

noncomputable def localMap : G k →ₐ[k] Localized k :=
  IsScalarTower.toAlgHom k (G k) (Localized k)

noncomputable def localParameter : (Localized k)ˣ where
  val := localMap k (gX k 0)
  inv := IsLocalization.Away.invSelf (gX k 0)
  val_inv := IsLocalization.Away.mul_invSelf (gX k 0)
  inv_val := by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf (gX k 0)

noncomputable def fromLaurent : Laurent k →ₐ[k] Localized k where
  __ := LaurentPolynomial.eval₂ ((localMap k).comp (baseMap k)).toRingHom (localParameter k)
  commutes' r := by
    change LaurentPolynomial.eval₂ ((localMap k).comp (baseMap k)).toRingHom
      (localParameter k) (algebraMap k (Laurent k) r) = algebraMap k (Localized k) r
    rw [LaurentPolynomial.algebraMap_apply, LaurentPolynomial.eval₂_C]
    exact ((localMap k).comp (baseMap k)).commutes r

/--
@isnad1 id=eq.0h2v.s11.56e5a3bee4cd from=translated src=- shape=8a452ba2 vocab=fc3193bd
-/
@[simp] theorem fromLaurent_C (r : B k) :
    fromLaurent k (LaurentPolynomial.C r) = localMap k (baseMap k r) :=
  LaurentPolynomial.eval₂_C _ _ r

/--
@isnad1 id=eq.0h2v.s11.17388a0ff4b5 from=translated src=- shape=2d55513d vocab=8a64100f
-/
@[simp] theorem fromLaurent_T (n : ℤ) :
    fromLaurent k (LaurentPolynomial.T n) = ((localParameter k) ^ n).val :=
  LaurentPolynomial.eval₂_T _ _ n

/--
@isnad1 id=eq.0h1v.s11.1bf12df9972e from=translated src=- shape=b7bf1f5b vocab=73c9bed7
-/
@[simp] theorem fromLaurent_T_one :
    fromLaurent k (LaurentPolynomial.T 1) = localMap k (gX k 0) := by
  simp [localParameter]

/--
@isnad1 id=eq.0h1v.s10.0b0cbe680e59 from=translated src=- shape=7fb637f9 vocab=52260c0d
-/
@[simp] theorem fromLaurent_T_neg_one :
    fromLaurent k (LaurentPolynomial.T (-1)) = IsLocalization.Away.invSelf (gX k 0) := by
  simp [localParameter]
  rfl

noncomputable def laurentValues : Fin 5 → Laurent k :=
  ![LaurentPolynomial.T 1, LaurentPolynomial.C (sB k), LaurentPolynomial.C (bX k 3),
    LaurentPolynomial.C (f0 k) * LaurentPolynomial.T (-1),
    LaurentPolynomial.C (g0 k) * LaurentPolynomial.T (-1)]

private theorem cancel_T (r : B k) :
    (LaurentPolynomial.T 1 : Laurent k) * (LaurentPolynomial.C r * LaurentPolynomial.T (-1)) =
      LaurentPolynomial.C r := by
  calc
    LaurentPolynomial.T 1 * (LaurentPolynomial.C r * LaurentPolynomial.T (-1)) =
        LaurentPolynomial.C r * (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) := by ring
    _ = LaurentPolynomial.C r := by rw [← LaurentPolynomial.T_add]; simp

set_option synthInstance.maxHeartbeats 160000 in
private theorem value_x :
    laurentValues k 1 ^ 2 - laurentValues k 2 ^ 2 +
      laurentValues k 0 * laurentValues k 3 = LaurentPolynomial.C (bX k 0) := by
  change LaurentPolynomial.C (sB k) ^ 2 - LaurentPolynomial.C (bX k 3) ^ 2 +
    LaurentPolynomial.T 1 * (LaurentPolynomial.C (f0 k) * LaurentPolynomial.T (-1)) = _
  rw [cancel_T]
  simp only [f0, map_add, map_sub, map_pow]
  ring

set_option synthInstance.maxHeartbeats 160000 in
private theorem value_y :
    laurentValues k 1 +
      (LaurentPolynomial.C (bX k 0) : Laurent k) *
        (LaurentPolynomial.C (bX k 0) + laurentValues k 2 ^ 2) =
      LaurentPolynomial.C (bX k 1) := by
  change LaurentPolynomial.C (sB k) + LaurentPolynomial.C (bX k 0) *
    (LaurentPolynomial.C (bX k 0) + LaurentPolynomial.C (bX k 3) ^ 2) = _
  simp only [sB, map_sub, map_mul, map_add, map_pow]
  ring

set_option synthInstance.maxHeartbeats 160000 in
private theorem value_z :
    laurentValues k 1 * LaurentPolynomial.C (bX k 0) +
      laurentValues k 0 * laurentValues k 4 = LaurentPolynomial.C (bX k 2) := by
  change LaurentPolynomial.C (sB k) * LaurentPolynomial.C (bX k 0) +
    LaurentPolynomial.T 1 * (LaurentPolynomial.C (g0 k) * LaurentPolynomial.T (-1)) = _
  rw [cancel_T]
  simp only [g0, map_sub, map_mul]
  ring

set_option synthInstance.maxHeartbeats 160000 in
private theorem laurentValues_relation :
    (let x := laurentValues k 1 ^ 2 - laurentValues k 2 ^ 2 +
      laurentValues k 0 * laurentValues k 3
     x ^ 2 * laurentValues k 3 - (1 + 2 * laurentValues k 1 * x) *
       laurentValues k 4 - laurentValues k 0 * laurentValues k 4 ^ 2) = 0 := by
  let e := (let x := laurentValues k 1 ^ 2 - laurentValues k 2 ^ 2 +
      laurentValues k 0 * laurentValues k 3
     x ^ 2 * laurentValues k 3 - (1 + 2 * laurentValues k 1 * x) *
       laurentValues k 4 - laurentValues k 0 * laurentValues k 4 ^ 2)
  have he : laurentValues k 0 * e = 0 := by
    dsimp only [e]
    rw [← quadric_identity (laurentValues k 0) (laurentValues k 1) (laurentValues k 2)
      (laurentValues k 3) (laurentValues k 4)]
    rw [value_x, value_y, value_z]
    have h := congrArg (LaurentPolynomial.C : B k →+* Laurent k) (b_relation k)
    simpa using h
  change e = 0
  calc
    e = LaurentPolynomial.T (-1) * (laurentValues k 0 * e) := by
      change e = LaurentPolynomial.T (-1) * (LaurentPolynomial.T 1 * e)
      rw [← mul_assoc, ← LaurentPolynomial.T_add]
      simp
    _ = 0 := by rw [he, mul_zero]

noncomputable def toLaurentBase : G k →ₐ[k] Laurent k :=
  Ideal.Quotient.liftₐ (idealG k) (aeval (laurentValues k)) (by
    change Ideal.span {Hstar k} ≤ RingHom.ker (aeval (laurentValues k)).toRingHom
    apply Ideal.span_le.mpr
    rintro r (rfl : r = Hstar k)
    change (aeval (laurentValues k)) (Hstar k) = 0
    simpa only [Hstar, xP, map_sub, map_add, map_mul, map_pow, map_one,
      map_ofNat, aeval_X] using laurentValues_relation k)

/--
@isnad1 id=eq.0h2v.s9.c33438878410 from=translated src=- shape=d22f8ec8 vocab=2bc46f74
-/
@[simp] theorem toLaurentBase_gX (i : Fin 5) :
    toLaurentBase k (gX k i) = laurentValues k i := by
  change (aeval (laurentValues k)) (X i) = laurentValues k i
  simp

/--
@isnad1 id=isunit.0h1v.s9.1a93e273fb7d from=translated src=- shape=7d2d87bb vocab=5026e26f
-/
theorem toLaurentBase_parameter_isUnit : IsUnit (toLaurentBase k (gX k 0)) := by
  rw [toLaurentBase_gX]
  exact LaurentPolynomial.isUnit_T (R := B k) 1

noncomputable def toLaurent : Localized k →ₐ[k] Laurent k :=
  IsLocalization.Away.liftAlgHom (A := k) (S := Localized k) (P := Laurent k)
    (gX k 0) (f := toLaurentBase k) (toLaurentBase_parameter_isUnit k)

/--
@isnad1 id=eq.0h2v.s11.d2ce6e84c571 from=translated src=- shape=c6fa4967 vocab=03c44d98
-/
@[simp] theorem toLaurent_localMap (r : G k) :
    toLaurent k (localMap k r) = toLaurentBase k r :=
  IsLocalization.Away.lift_eq (S := Localized k) (gX k 0)
    (toLaurentBase_parameter_isUnit k) r

/--
@isnad1 id=eq.0h1v.s9.5be839f8aa54 from=translated src=- shape=5fef770d vocab=dc71aed7
-/
@[simp] theorem toLaurentBase_xG :
    toLaurentBase k (xG k) = LaurentPolynomial.C (bX k 0) := by
  simpa only [xG, map_add, map_sub, map_pow, map_mul, toLaurentBase_gX] using value_x k

/--
@isnad1 id=eq.0h1v.s9.a4ded78f3fe6 from=translated src=- shape=5fef770d vocab=0ac251d0
-/
@[simp] theorem toLaurentBase_yG :
    toLaurentBase k (yG k) = LaurentPolynomial.C (bX k 1) := by
  simpa only [yG, map_add, map_mul, map_pow, toLaurentBase_xG, toLaurentBase_gX]
    using value_y k

/--
@isnad1 id=eq.0h1v.s9.f904be92fe8a from=translated src=- shape=5fef770d vocab=d7d60075
-/
@[simp] theorem toLaurentBase_zG :
    toLaurentBase k (zG k) = LaurentPolynomial.C (bX k 2) := by
  simpa only [zG, map_add, map_mul, toLaurentBase_xG, toLaurentBase_gX] using value_z k

 /--
 @isnad1 id=eq.0h1v.s10.6495f0d853f9 from=translated src=- shape=65e826fe vocab=84376e5b
 -/
 theorem toLaurentBase_comp_baseMap :
    (toLaurentBase k).comp (baseMap k) =
      IsScalarTower.toAlgHom k (B k) (Laurent k) := by
  apply Ideal.Quotient.algHom_ext k
  apply MvPolynomial.algHom_ext
  intro i
  change toLaurentBase k (baseMap k (bX k i)) = LaurentPolynomial.C (bX k i)
  fin_cases i <;> simp [laurentValues]

/--
@isnad1 id=eq.0h2v.s10.f2e0baaf3d4a from=translated src=- shape=bb406035 vocab=d1dd1bb3
-/
@[simp] theorem toLaurentBase_baseMap (r : B k) :
    toLaurentBase k (baseMap k r) = LaurentPolynomial.C r :=
  DFunLike.congr_fun (toLaurentBase_comp_baseMap k) r

private theorem parameter_cancel (r : Localized k) :
    (localMap k (gX k 0) * r) * IsLocalization.Away.invSelf (gX k 0) = r := by
  calc
    (localMap k (gX k 0) * r) * IsLocalization.Away.invSelf (gX k 0) =
        r * (localMap k (gX k 0) * IsLocalization.Away.invSelf (gX k 0)) := by ring
    _ = r := by rw [show localMap k (gX k 0) * IsLocalization.Away.invSelf (gX k 0) = 1 from
        IsLocalization.Away.mul_invSelf (gX k 0), mul_one]

 /--
 @isnad1 id=eq.0h1v.s10.eaa88256b143 from=translated src=- shape=9ec8b135 vocab=3f45503f
 -/
 theorem fromLaurent_comp_toLaurentBase :
    (fromLaurent k).comp (toLaurentBase k) = localMap k := by
  apply Ideal.Quotient.algHom_ext k
  apply MvPolynomial.algHom_ext
  intro i
  change fromLaurent k (toLaurentBase k (gX k i)) = localMap k (gX k i)
  fin_cases i
  · simp [laurentValues, localParameter]
  · simp [laurentValues]
  · simp [laurentValues]
  · simp only [toLaurentBase_gX]
    change fromLaurent k (LaurentPolynomial.C (f0 k) * LaurentPolynomial.T (-1)) = _
    rw [map_mul, fromLaurent_C, fromLaurent_T_neg_one, baseMap_f0, map_mul, parameter_cancel]
    rfl
  · simp only [toLaurentBase_gX]
    change fromLaurent k (LaurentPolynomial.C (g0 k) * LaurentPolynomial.T (-1)) = _
    rw [map_mul, fromLaurent_C, fromLaurent_T_neg_one, baseMap_g0, map_mul, parameter_cancel]
    rfl

/--
@isnad1 id=eq.0h2v.s11.3f0b8fd4768f from=translated src=- shape=c6fa4967 vocab=1454d9cd
-/
@[simp] theorem fromLaurent_toLaurentBase (r : G k) :
    fromLaurent k (toLaurentBase k r) = localMap k r :=
  DFunLike.congr_fun (fromLaurent_comp_toLaurentBase k) r

/--
@isnad1 id=eq.0h1v.s10.6fbdc4deab4f from=translated src=- shape=4f5a5c06 vocab=2fbccf79
-/
@[simp] theorem toLaurent_invSelf :
    toLaurent k (IsLocalization.Away.invSelf (gX k 0)) = LaurentPolynomial.T (-1) := by
  have h := congrArg (toLaurent k) (IsLocalization.Away.mul_invSelf
    (S := Localized k) (gX k 0))
  change toLaurent k (localMap k (gX k 0) * IsLocalization.Away.invSelf (gX k 0)) =
    toLaurent k 1 at h
  simp only [map_mul, map_one, toLaurent_localMap, toLaurentBase_gX] at h
  change LaurentPolynomial.T 1 * toLaurent k (IsLocalization.Away.invSelf (gX k 0)) = 1 at h
  calc
    toLaurent k (IsLocalization.Away.invSelf (gX k 0)) =
        LaurentPolynomial.T (-1) * (LaurentPolynomial.T 1 *
          toLaurent k (IsLocalization.Away.invSelf (gX k 0))) := by
      rw [← mul_assoc, ← LaurentPolynomial.T_add]
      simp
    _ = LaurentPolynomial.T (-1) := by rw [h, mul_one]

end StableCoordinate.LaurentPresentation

end OAI
