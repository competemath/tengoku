import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.DeterminantRing
import Tengoku

namespace OAI

/-!
# Explicit affine charts for the determinant ring

These are the `a`- and `d`-localizations in Section 5, not the bundle charts
in Section 4. The coefficient algebra has independent variables `a,d,u`.
-/

namespace StableCoordinate.DeterminantRing

open MvPolynomial

variable (k : Type*) [CommRing k]

abbrev BaseAway (i : Fin 3) := Localization.Away (X i : Base k)
abbrev Chart (i : Fin 3) := Polynomial (BaseAway k i)
abbrev AwayA := Localization.Away (a k)
abbrev AwayD := Localization.Away (d k)

noncomputable def chartVariable (i j : Fin 3) : Chart k i :=
  Polynomial.C (algebraMap (Base k) (BaseAway k i) (X j))
noncomputable def chartInverse (i : Fin 3) : Chart k i :=
  Polynomial.C (IsLocalization.Away.invSelf (X i : Base k))

/--
@isnad1 id=eq.0h2v.s9.36f44271e73f from=translated src=- shape=d2656387 vocab=02104036
-/
@[simp] theorem chartVariable_mul_inverse (i : Fin 3) :
    chartVariable k i i * chartInverse k i = 1 := by
  rw [chartVariable, chartInverse, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]

/--
@isnad1 id=isunit.0h2v.s8.6da655fd9327 from=translated src=- shape=0a5d180f vocab=3efce134
-/
theorem chartVariable_isUnit (i : Fin 3) : IsUnit (chartVariable k i i) :=
  isUnit_iff_exists_inv.mpr ⟨chartInverse k i, chartVariable_mul_inverse k i⟩

noncomputable def chartMapA : C k →ₐ[k] Chart k 0 :=
  lift (chartVariable k 0 0) (chartVariable k 0 1) Polynomial.X
    (chartInverse k 0 * (1 + Polynomial.X * chartVariable k 0 1))
    (chartVariable k 0 2) (by
      calc
        _ = (chartVariable k 0 0 * chartInverse k 0) *
            (1 + Polynomial.X * chartVariable k 0 1) -
            Polynomial.X * chartVariable k 0 1 := by ring
        _ = 1 := by rw [chartVariable_mul_inverse]; ring)

/--
@isnad1 id=eq.0h1v.s11.cba793a13443 from=translated src=- shape=ad86aace vocab=aa87d4d7
-/
@[simp] theorem chartMapA_a : chartMapA k (a k) = chartVariable k 0 0 := by
  simp [chartMapA]
/--
@isnad1 id=eq.0h1v.s11.1abc2a699cb6 from=translated src=- shape=ad86aace vocab=02ff0805
-/
@[simp] theorem chartMapA_d : chartMapA k (d k) = chartVariable k 0 1 := by
  simp [chartMapA]
/--
@isnad1 id=eq.0h1v.s11.054a395d6d84 from=translated src=- shape=9de953ec vocab=cb0b29c6
-/
@[simp] theorem chartMapA_b : chartMapA k (b k) = Polynomial.X := by
  simp [chartMapA]
/--
@isnad1 id=eq.0h1v.s12.5746c0ec8c59 from=translated src=- shape=0e525172 vocab=f1214a69
-/
@[simp] theorem chartMapA_c : chartMapA k (c k) =
    chartInverse k 0 * (1 + Polynomial.X * chartVariable k 0 1) := by
  simp [chartMapA]
/--
@isnad1 id=eq.0h1v.s11.f29dbf418e42 from=translated src=- shape=ad86aace vocab=19419da5
-/
@[simp] theorem chartMapA_u : chartMapA k (u k) = chartVariable k 0 2 := by
  simp [chartMapA]

noncomputable def toChartA : AwayA k →ₐ[k] Chart k 0 :=
  IsLocalization.Away.liftAlgHom (a k)
    (show IsUnit (chartMapA k (a k)) by rw [chartMapA_a]; exact chartVariable_isUnit k 0)

/--
@isnad1 id=eq.0h2v.s12.935fbadbd737 from=translated src=- shape=e5e4f2c8 vocab=d92b0ef7
-/
@[simp] theorem toChartA_algebraMap (r : C k) :
    toChartA k (algebraMap (C k) (AwayA k) r) = chartMapA k r := by
  simp [toChartA, IsLocalization.Away.liftAlgHom_apply]

noncomputable def baseToAwayA : Base k →ₐ[k] AwayA k :=
  (Algebra.algHom k (C k) (AwayA k)).comp baseMap

/--
@isnad1 id=eq.0h1v.s10.fa74eeda062e from=translated src=- shape=2b0dc263 vocab=47881daa
-/
@[simp] theorem baseToAwayA_X0 : baseToAwayA k (X 0) =
    algebraMap (C k) (AwayA k) (a k) := by simp [baseToAwayA, Algebra.algHom]
/--
@isnad1 id=eq.0h1v.s10.9f5b560f99a5 from=translated src=- shape=2b0dc263 vocab=5cef3af2
-/
@[simp] theorem baseToAwayA_X1 : baseToAwayA k (X 1) =
    algebraMap (C k) (AwayA k) (d k) := by simp [baseToAwayA, Algebra.algHom]
/--
@isnad1 id=eq.0h1v.s10.81cfa4ff2281 from=translated src=- shape=2b0dc263 vocab=e77c2a8e
-/
@[simp] theorem baseToAwayA_X2 : baseToAwayA k (X 2) =
    algebraMap (C k) (AwayA k) (u k) := by simp [baseToAwayA, Algebra.algHom]

noncomputable def coefficientFromChartA : BaseAway k 0 →ₐ[k] AwayA k :=
  IsLocalization.Away.liftAlgHom (X 0 : Base k)
    (show IsUnit (baseToAwayA k (X 0)) by
      rw [baseToAwayA_X0]
      exact IsLocalization.Away.algebraMap_isUnit (a k))

/--
@isnad1 id=eq.0h2v.s12.97a09d20f4df from=translated src=- shape=b0dbb49b vocab=8adf1b7c
-/
@[simp] theorem coefficientFromChartA_algebraMap (r : Base k) :
    coefficientFromChartA k (algebraMap (Base k) (BaseAway k 0) r) = baseToAwayA k r := by
  simp [coefficientFromChartA, IsLocalization.Away.liftAlgHom_apply]

noncomputable def fromChartA : Chart k 0 →ₐ[k] AwayA k :=
  Polynomial.aevalTower (coefficientFromChartA k) (algebraMap (C k) (AwayA k) (b k))

/--
@isnad1 id=eq.0h1v.s11.12b6a6c5e89f from=translated src=- shape=96ed3727 vocab=064166fe
-/
@[simp] theorem fromChartA_X : fromChartA k Polynomial.X =
    algebraMap (C k) (AwayA k) (b k) := by simp [fromChartA]
/--
@isnad1 id=eq.0h2v.s12.04396abb2170 from=translated src=- shape=5b6264f5 vocab=74f5c18f
-/
@[simp] theorem fromChartA_C (r : BaseAway k 0) :
    fromChartA k (Polynomial.C r) = coefficientFromChartA k r := by simp [fromChartA]
/--
@isnad1 id=eq.0h2v.s11.b871976e5733 from=translated src=- shape=23a0eb24 vocab=7857ff07
-/
@[simp] theorem fromChartA_variable (i : Fin 3) :
    fromChartA k (chartVariable k 0 i) = baseToAwayA k (X i) := by
  simp [chartVariable]

private theorem map_invSelf_eq {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] (r : R) [IsLocalization.Away r S] (f : S →+* T) (y : T)
    (hy : f (algebraMap R S r) * y = 1) :
    f (IsLocalization.Away.invSelf r) = y := by
  apply ((IsLocalization.Away.algebraMap_isUnit r).map f).mul_left_cancel
  rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one, hy]

/--
@isnad1 id=eq.0h1v.s11.78eacbbd3cf4 from=translated src=- shape=879e5de3 vocab=aec04bd9
-/
@[simp] theorem fromChartA_inverse :
    fromChartA k (chartInverse k 0) = IsLocalization.Away.invSelf (a k) := by
  rw [chartInverse, fromChartA_C]
  apply map_invSelf_eq (X 0 : Base k) (coefficientFromChartA k).toRingHom
  change coefficientFromChartA k (algebraMap (Base k) (BaseAway k 0) (X 0)) *
    IsLocalization.Away.invSelf (a k) = 1
  simp

/--
@isnad1 id=eq.0h1v.s11.d766266e7cd1 from=translated src=- shape=ba9adcbb vocab=d04a35cb
-/
@[simp] theorem toChartA_inverse :
    toChartA k (IsLocalization.Away.invSelf (a k)) = chartInverse k 0 := by
  apply map_invSelf_eq (a k) (toChartA k).toRingHom
  change toChartA k (algebraMap (C k) (AwayA k) (a k)) * chartInverse k 0 = 1
  simp

noncomputable def chartMapD : C k →ₐ[k] Chart k 1 :=
  lift (chartVariable k 1 0) (chartVariable k 1 1)
    (chartInverse k 1 * (chartVariable k 1 0 * Polynomial.X - 1))
    Polynomial.X (chartVariable k 1 2) (by
      calc
        _ = chartVariable k 1 0 * Polynomial.X -
            (chartVariable k 1 1 * chartInverse k 1) *
            (chartVariable k 1 0 * Polynomial.X - 1) := by ring
        _ = 1 := by rw [chartVariable_mul_inverse]; ring)

/--
@isnad1 id=eq.0h1v.s11.efd4e945ce88 from=translated src=- shape=ad86aace vocab=5d178966
-/
@[simp] theorem chartMapD_a : chartMapD k (a k) = chartVariable k 1 0 := by
  simp [chartMapD]
/--
@isnad1 id=eq.0h1v.s11.8ab47f0b8ead from=translated src=- shape=ad86aace vocab=76ed7943
-/
@[simp] theorem chartMapD_d : chartMapD k (d k) = chartVariable k 1 1 := by
  simp [chartMapD]
/--
@isnad1 id=eq.0h1v.s12.a09ce2cb8a81 from=translated src=- shape=14299771 vocab=22ab2de4
-/
@[simp] theorem chartMapD_b : chartMapD k (b k) =
    chartInverse k 1 * (chartVariable k 1 0 * Polynomial.X - 1) := by
  simp [chartMapD]
/--
@isnad1 id=eq.0h1v.s11.0bca9940a5d3 from=translated src=- shape=9de953ec vocab=07f38289
-/
@[simp] theorem chartMapD_c : chartMapD k (c k) = Polynomial.X := by
  simp [chartMapD]
/--
@isnad1 id=eq.0h1v.s11.9e18c5efdf96 from=translated src=- shape=ad86aace vocab=f3ec7f9e
-/
@[simp] theorem chartMapD_u : chartMapD k (u k) = chartVariable k 1 2 := by
  simp [chartMapD]

noncomputable def toChartD : AwayD k →ₐ[k] Chart k 1 :=
  IsLocalization.Away.liftAlgHom (d k)
    (show IsUnit (chartMapD k (d k)) by rw [chartMapD_d]; exact chartVariable_isUnit k 1)

/--
@isnad1 id=eq.0h2v.s12.c6543851fe04 from=translated src=- shape=e5e4f2c8 vocab=39f0f385
-/
@[simp] theorem toChartD_algebraMap (r : C k) :
    toChartD k (algebraMap (C k) (AwayD k) r) = chartMapD k r := by
  simp [toChartD, IsLocalization.Away.liftAlgHom_apply]

noncomputable def baseToAwayD : Base k →ₐ[k] AwayD k :=
  (Algebra.algHom k (C k) (AwayD k)).comp baseMap

/--
@isnad1 id=eq.0h1v.s10.ebc6e0fd1402 from=translated src=- shape=2b0dc263 vocab=5af33873
-/
@[simp] theorem baseToAwayD_X0 : baseToAwayD k (X 0) =
    algebraMap (C k) (AwayD k) (a k) := by simp [baseToAwayD, Algebra.algHom]
/--
@isnad1 id=eq.0h1v.s10.7ae430209300 from=translated src=- shape=2b0dc263 vocab=4554f21f
-/
@[simp] theorem baseToAwayD_X1 : baseToAwayD k (X 1) =
    algebraMap (C k) (AwayD k) (d k) := by simp [baseToAwayD, Algebra.algHom]
/--
@isnad1 id=eq.0h1v.s10.8735f9b44c4d from=translated src=- shape=2b0dc263 vocab=212bec57
-/
@[simp] theorem baseToAwayD_X2 : baseToAwayD k (X 2) =
    algebraMap (C k) (AwayD k) (u k) := by simp [baseToAwayD, Algebra.algHom]

noncomputable def coefficientFromChartD : BaseAway k 1 →ₐ[k] AwayD k :=
  IsLocalization.Away.liftAlgHom (X 1 : Base k)
    (show IsUnit (baseToAwayD k (X 1)) by
      rw [baseToAwayD_X1]
      exact IsLocalization.Away.algebraMap_isUnit (d k))

/--
@isnad1 id=eq.0h2v.s12.7a4a9995e89f from=translated src=- shape=b0dbb49b vocab=4522a1cb
-/
@[simp] theorem coefficientFromChartD_algebraMap (r : Base k) :
    coefficientFromChartD k (algebraMap (Base k) (BaseAway k 1) r) = baseToAwayD k r := by
  simp [coefficientFromChartD, IsLocalization.Away.liftAlgHom_apply]

noncomputable def fromChartD : Chart k 1 →ₐ[k] AwayD k :=
  Polynomial.aevalTower (coefficientFromChartD k) (algebraMap (C k) (AwayD k) (c k))

/--
@isnad1 id=eq.0h1v.s11.920259c3a5fe from=translated src=- shape=96ed3727 vocab=0de191d7
-/
@[simp] theorem fromChartD_X : fromChartD k Polynomial.X =
    algebraMap (C k) (AwayD k) (c k) := by simp [fromChartD]
/--
@isnad1 id=eq.0h2v.s12.3580791c7b6b from=translated src=- shape=5b6264f5 vocab=a68b5639
-/
@[simp] theorem fromChartD_C (r : BaseAway k 1) :
    fromChartD k (Polynomial.C r) = coefficientFromChartD k r := by simp [fromChartD]
/--
@isnad1 id=eq.0h2v.s11.3929732f224c from=translated src=- shape=23a0eb24 vocab=4bfedc30
-/
@[simp] theorem fromChartD_variable (i : Fin 3) :
    fromChartD k (chartVariable k 1 i) = baseToAwayD k (X i) := by
  simp [chartVariable]

/--
@isnad1 id=eq.0h1v.s11.290e280420cd from=translated src=- shape=879e5de3 vocab=4632f180
-/
@[simp] theorem fromChartD_inverse :
    fromChartD k (chartInverse k 1) = IsLocalization.Away.invSelf (d k) := by
  rw [chartInverse, fromChartD_C]
  apply map_invSelf_eq (X 1 : Base k) (coefficientFromChartD k).toRingHom
  change coefficientFromChartD k (algebraMap (Base k) (BaseAway k 1) (X 1)) *
    IsLocalization.Away.invSelf (d k) = 1
  simp

/--
@isnad1 id=eq.0h1v.s11.7a80a89110ea from=translated src=- shape=ba9adcbb vocab=2b61728d
-/
@[simp] theorem toChartD_inverse :
    toChartD k (IsLocalization.Away.invSelf (d k)) = chartInverse k 1 := by
  apply map_invSelf_eq (d k) (toChartD k).toRingHom
  change toChartD k (algebraMap (C k) (AwayD k) (d k)) * chartInverse k 1 = 1
  simp

/--
@isnad1 id=eq.0h1v.s12.a9bc95259c68 from=translated src=- shape=5b6ce323 vocab=44653198
-/
theorem chartMapA_comp_baseMap :
    (chartMapA k).comp baseMap =
      (Polynomial.CAlgHom : BaseAway k 0 →ₐ[k] Chart k 0).comp
        (Algebra.algHom k (Base k) (BaseAway k 0)) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [baseMap, chartVariable, Algebra.algHom]

/--
@isnad1 id=eq.0h1v.s12.e0c6c6ade11e from=translated src=- shape=5b6ce323 vocab=b6d6e5ef
-/
theorem chartMapD_comp_baseMap :
    (chartMapD k).comp baseMap =
      (Polynomial.CAlgHom : BaseAway k 1 →ₐ[k] Chart k 1).comp
        (Algebra.algHom k (Base k) (BaseAway k 1)) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [baseMap, chartVariable, Algebra.algHom]

/--
@isnad1 id=eq.0h2v.s12.99d42fbc624f from=translated src=- shape=7de9e69f vocab=ecb5b84d
-/
@[simp] theorem chartMapA_baseMap (r : Base k) :
    chartMapA k (baseMap r) = Polynomial.C (algebraMap (Base k) (BaseAway k 0) r) := by
  exact AlgHom.congr_fun (chartMapA_comp_baseMap k) r

/--
@isnad1 id=eq.0h2v.s12.204d19171237 from=translated src=- shape=7de9e69f vocab=8f62cf64
-/
@[simp] theorem chartMapD_baseMap (r : Base k) :
    chartMapD k (baseMap r) = Polynomial.C (algebraMap (Base k) (BaseAway k 1) r) := by
  exact AlgHom.congr_fun (chartMapD_comp_baseMap k) r

/-- Algebraic independence of `a,d,u` in the determinant quotient.
@isnad1 id=injectiv.0h1v.s8.6862b5bc8b2c from=translated src=- shape=b2a48bc0 vocab=018d4b82
-/
theorem baseMap_injective [IsDomain k] : Function.Injective (baseMap (k := k)) := by
  intro r s h
  have h' := congrArg (chartMapA k) h
  simp only [chartMapA_baseMap] at h'
  apply IsLocalization.injective (BaseAway k 0)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (MvPolynomial.X_ne_zero (0 : Fin 3)))
  exact Polynomial.C_injective h'

/-- Compatibility with the actual polynomial coefficient algebra.-/
noncomputable def chartMapAOverBase : C k →ₐ[Base k] Chart k 0 where
  __ := (chartMapA k).toRingHom
  commutes' r := chartMapA_baseMap k r

/-- Compatibility with the actual polynomial coefficient algebra.-/
noncomputable def chartMapDOverBase : C k →ₐ[Base k] Chart k 1 where
  __ := (chartMapD k).toRingHom
  commutes' r := chartMapD_baseMap k r

noncomputable instance coefficientAlgebraA : Algebra (BaseAway k 0) (AwayA k) :=
  (coefficientFromChartA k).toRingHom.toAlgebra
noncomputable instance coefficientAlgebraD : Algebra (BaseAway k 1) (AwayD k) :=
  (coefficientFromChartD k).toRingHom.toAlgebra

end StableCoordinate.DeterminantRing

end OAI
