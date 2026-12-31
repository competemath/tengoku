import Tengoku

namespace OAI

/-!
# Algebra of the two charts of the determinant bundle

This module formalizes the quadric-to-determinant-ring map in Section 4 of the source.
All variables are independent before taking the displayed principal-ideal quotient.
The chosen sections over `D(z+1)` and `D(z)` prove the base map injective without
assuming that the quadric ring is a domain.
-/

noncomputable section

namespace StableCoordinate.BundleCharts

open MvPolynomial

variable (K : Type*) [CommRing K]

/-- Defining ideal of the quadric with independent coordinates `(x,y,z,u)`.-/
def quadricIdeal : Ideal (MvPolynomial (Fin 4) K) :=
  Ideal.span {X 0 * X 1 - X 2 * (X 2 + 1)}

/-- Coordinate ring of the quadric times the affine `u`-line.-/
abbrev QuadricRing := MvPolynomial (Fin 4) K ⧸ quadricIdeal K

/-- Defining ideal of the determinant-one ring with coordinates `(a,d,b,c,u)`.-/
def determinantIdeal : Ideal (MvPolynomial (Fin 5) K) :=
  Ideal.span {X 0 * X 3 - X 2 * X 1 - 1}

/-- Coordinate ring of `SL₂ × A¹`, in the source's coordinate order.-/
abbrev DeterminantRing := MvPolynomial (Fin 5) K ⧸ determinantIdeal K

/-- The four quotient generators `(x,y,z,u)`.-/
def qgen (i : Fin 4) : QuadricRing K := Ideal.Quotient.mk _ (X i)

/-- The five quotient generators `(a,d,b,c,u)`.-/
def dgen (i : Fin 5) : DeterminantRing K := Ideal.Quotient.mk _ (X i)

/--
@isnad1 id=eq.0h1v.s8.c53bf8e60439 from=translated src=- shape=2b0095cf vocab=e4089719
-/
theorem quadric_relation : qgen K 0 * qgen K 1 = qgen K 2 * (qgen K 2 + 1) := by
  apply sub_eq_zero.mp
  have h : Ideal.Quotient.mk (quadricIdeal K)
      (X 0 * X 1 - X 2 * (X 2 + 1) : MvPolynomial (Fin 4) K) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (Set.mem_singleton _)
  simpa only [map_sub, map_mul, map_add, map_one, qgen] using h

/--
@isnad1 id=eq.0h1v.s8.8e2c5a35c5b1 from=translated src=- shape=f0ceab43 vocab=1416dc2a
-/
theorem determinant_relation : dgen K 0 * dgen K 3 - dgen K 2 * dgen K 1 = 1 := by
  apply sub_eq_zero.mp
  have h : Ideal.Quotient.mk (determinantIdeal K)
      (X 0 * X 3 - X 2 * X 1 - 1 : MvPolynomial (Fin 5) K) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (Set.mem_singleton _)
  simpa only [map_sub, map_mul, map_one, dgen] using h

/-- The map of polynomial rings underlying `x=ab, y=dc, z=db, u=u`.-/
def basePolynomialMap : MvPolynomial (Fin 4) K →ₐ[K] DeterminantRing K :=
  MvPolynomial.aeval ![dgen K 0 * dgen K 2, dgen K 1 * dgen K 3,
    dgen K 1 * dgen K 2, dgen K 4]

/--
@isnad1 id=le.0h1v.s9.7dbaa3d7f892 from=translated src=- shape=95c8cb21 vocab=4e36ea46
-/
theorem quadricIdeal_le_ker_basePolynomialMap :
    quadricIdeal K ≤ RingHom.ker (basePolynomialMap K).toRingHom := by
  rw [quadricIdeal, Ideal.span_singleton_le_iff_mem]
  change basePolynomialMap K (X 0 * X 1 - X 2 * (X 2 + 1)) = 0
  simp only [basePolynomialMap, map_mul, map_sub, map_add, map_one, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h := determinant_relation K
  linear_combination (dgen K 1 * dgen K 2) * h

/-- The source's quadric-to-determinant-ring map.-/
def baseMap : QuadricRing K →ₐ[K] DeterminantRing K :=
  Ideal.Quotient.liftₐ (quadricIdeal K) (basePolynomialMap K)
    (fun _ h => quadricIdeal_le_ker_basePolynomialMap K h)

/--
@isnad1 id=eq.0h2v.s9.4e8fc6809047 from=translated src=- shape=77a6fffd vocab=9647f869
-/
@[simp] theorem baseMap_qgen (i : Fin 4) :
    baseMap K (qgen K i) =
      ![dgen K 0 * dgen K 2, dgen K 1 * dgen K 3,
        dgen K 1 * dgen K 2, dgen K 4] i := by
  change basePolynomialMap K (X i) = _
  simp [basePolynomialMap]

/-- The base chart `D(z+1)`.-/
abbrev ChartA := Localization.Away (qgen K 2 + 1)

/-- The base chart `D(z)`.-/
abbrev ChartD := Localization.Away (qgen K 2)

/-- Base-chart coordinate functions.-/
def agen (i : Fin 4) : ChartA K := algebraMap (QuadricRing K) _ (qgen K i)

/-- Base-chart coordinate functions.-/
def zgen (i : Fin 4) : ChartD K := algebraMap (QuadricRing K) _ (qgen K i)

/-- Inverse of `z+1` on the first chart.-/
def ainv : ChartA K := IsLocalization.Away.invSelf (qgen K 2 + 1)

/-- Inverse of `z` on the second chart.-/
def zinv : ChartD K := IsLocalization.Away.invSelf (qgen K 2)

/--
@isnad1 id=eq.0h1v.s9.387b5196d944 from=translated src=- shape=90e93ad9 vocab=bb69eb61
-/
@[simp] theorem zgen_mul_zinv : zgen K 2 * zinv K = 1 := by
  exact IsLocalization.Away.mul_invSelf (qgen K 2) (S := ChartD K)

/-- The section with `a=1` over `D(z+1)`, expressed on polynomial generators.-/
def sectionAPolynomialMap : MvPolynomial (Fin 5) K →ₐ[K] ChartA K :=
  MvPolynomial.aeval ![1, agen K 1 * ainv K, agen K 0, agen K 2 + 1, agen K 3]

/-- The section with `d=1` over `D(z)`, expressed on polynomial generators.-/
def sectionDPolynomialMap : MvPolynomial (Fin 5) K →ₐ[K] ChartD K :=
  MvPolynomial.aeval ![zgen K 0 * zinv K, 1, zgen K 2, zgen K 1, zgen K 3]

/--
@isnad1 id=eq.0h1v.s9.ffaae0541b61 from=translated src=- shape=23666d26 vocab=bb69eb61
-/
theorem sectionD_x : (zgen K 0 * zinv K) * zgen K 2 = zgen K 0 := by
  linear_combination (zgen K 0) * (zgen_mul_zinv K)

/-- The two principal opens cover the base: vanishing on both localizations forces zero.
This argument works over an arbitrary commutative coefficient ring, without a domain assumption.-/
theorem eq_zero_of_chartA_eq_zero_of_chartD_eq_zero (p : QuadricRing K)
    (hA : algebraMap (QuadricRing K) (ChartA K) p = 0)
    (hD : algebraMap (QuadricRing K) (ChartD K) p = 0) : p = 0 := by
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq
    (x := qgen K 2 + 1) (S := ChartA K) (a := p) (b := 0) (by simpa only [map_zero] using hA)
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq
    (x := qgen K 2) (S := ChartD K) (a := p) (b := 0) (by simpa only [map_zero] using hD)
  simp only [mul_zero] at hn hm
  have hcop : IsCoprime (qgen K 2 + 1) (qgen K 2) :=
    IsCoprime.add_one_left_of_dvd (dvd_refl _)
  obtain ⟨s, t, hst⟩ := hcop.pow (m := n) (n := m)
  calc
    p = (s * (qgen K 2 + 1) ^ n + t * qgen K 2 ^ m) * p := by rw [hst, one_mul]
    _ = s * ((qgen K 2 + 1) ^ n * p) + t * (qgen K 2 ^ m * p) := by ring
    _ = 0 := by rw [hn, hm]; ring

end StableCoordinate.BundleCharts

end

end OAI
