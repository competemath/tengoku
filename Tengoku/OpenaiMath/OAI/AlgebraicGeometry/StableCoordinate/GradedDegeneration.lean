import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.GradedRelation
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.HomogeneousQuotient
import Tengoku

namespace OAI

/-!
# The actual integer grading of the degeneration ring

The quotient `G = k[p,s,u,F,J]/(Hstar)` carries the grading with weights
`(-1,0,0,1,1)`.  This file constructs that grading, rather than assuming it,
and records the degree-zero quadric coordinates used in the Laurent picture.
It does not identify `G` with the associated graded ring of `A`.
-/

noncomputable section

namespace StableCoordinate.Obstruction

open MvPolynomial

variable (k : Type*) [CommRing k]

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The degree-`n` submodule in the actual principal quotient `G`.-/
def gPiece (n : ℤ) : Submodule k (G k) :=
  HomogeneousQuotient.piece (weightedHomogeneousSubmodule k presentationWeight) (idealG k) n

/-- Quotient homogeneity gives a genuine integer-graded algebra structure.-/
instance gGradedAlgebra : GradedAlgebra (gPiece k) :=
  HomogeneousQuotient.gradedAlgebra (weightedHomogeneousSubmodule k presentationWeight)
    (idealG k) (idealG_homogeneous k)

/-- Images of weighted-homogeneous polynomials lie in the specified quotient piece.
@isnad1 id=mem.1h3v.s10.a763ee7553fb from=translated src=- shape=58bf4ef5 vocab=137b3e6c
-/
theorem mk_mem_gPiece {n : ℤ} {q : P k 5}
    (hq : q.IsWeightedHomogeneous presentationWeight n) :
    Ideal.Quotient.mk (idealG k) q ∈ gPiece k n :=
  HomogeneousQuotient.mk_mem_piece _ _ hq

/-- Each presentation generator retains its assigned (possibly negative) weight.
@isnad1 id=mem.0h2v.s9.4bac600d4184 from=translated src=- shape=0037b158 vocab=a3d49d26
-/
theorem gX_mem_piece (i : Fin 5) : gX k i ∈ gPiece k (presentationWeight i) :=
  mk_mem_gPiece k (isWeightedHomogeneous_X k presentationWeight i)

/-- The weight-zero invariant `x` in the degeneration ring.-/
def xG : G k := gX k 1 ^ 2 - gX k 2 ^ 2 + gX k 0 * gX k 3

/-- The weight-zero invariant `y` in the degeneration ring.-/
def yG : G k := gX k 1 + xG k * (xG k + gX k 2 ^ 2)

/-- The weight-zero invariant `z` in the degeneration ring.-/
def zG : G k := gX k 1 * xG k + gX k 0 * gX k 4

/--
@isnad1 id=eq.0h1v.s9.5b5e1865a895 from=translated src=- shape=eeb8d9c3 vocab=b5e4db16
-/
@[simp] theorem mk_xP : Ideal.Quotient.mk (idealG k) (xP k) = xG k := by
  simp [xP, xG, gX]

/-- The distinguished determinant invariant is homogeneous of degree zero.
@isnad1 id=mem.0h1v.s9.50612784b0a3 from=translated src=- shape=1be9b13a vocab=d2ffd4a9
-/
theorem xG_mem_piece : xG k ∈ gPiece k 0 := by
  simpa using mk_mem_gPiece k (xP_homogeneous k)

/-- Products of two degree-zero elements again have degree zero.
@isnad1 id=mem.2h3v.s11.ddc454cb2a03 from=translated src=- shape=7a98aa2d vocab=c7391099
-/
theorem mul_mem_gPiece_zero {a b : G k} (ha : a ∈ gPiece k 0) (hb : b ∈ gPiece k 0) :
    a * b ∈ gPiece k 0 := by
  simpa using SetLike.GradedMul.mul_mem ha hb

/-- The second quadric coordinate has degree zero.
@isnad1 id=mem.0h1v.s9.4d2f59531a50 from=translated src=- shape=1be9b13a vocab=1aa11748
-/
theorem yG_mem_piece : yG k ∈ gPiece k 0 := by
  have hs : gX k 1 ∈ gPiece k 0 := by simpa [presentationWeight] using gX_mem_piece k 1
  have hu : gX k 2 ∈ gPiece k 0 := by simpa [presentationWeight] using gX_mem_piece k 2
  have hu2 : gX k 2 ^ 2 ∈ gPiece k 0 := by
    simpa [pow_two] using mul_mem_gPiece_zero k hu hu
  exact (gPiece k 0).add_mem hs
    (mul_mem_gPiece_zero k (xG_mem_piece k) ((gPiece k 0).add_mem (xG_mem_piece k) hu2))

/-- The third quadric coordinate has degree zero.
@isnad1 id=mem.0h1v.s9.2581014585dd from=translated src=- shape=1be9b13a vocab=452ce0fb
-/
theorem zG_mem_piece : zG k ∈ gPiece k 0 := by
  have hs : gX k 1 ∈ gPiece k 0 := by simpa [presentationWeight] using gX_mem_piece k 1
  have hpJ : gX k 0 * gX k 4 ∈ gPiece k 0 := by
    simpa [presentationWeight] using
      SetLike.GradedMul.mul_mem (gX_mem_piece k 0) (gX_mem_piece k 4)
  exact (gPiece k 0).add_mem (mul_mem_gPiece_zero k hs (xG_mem_piece k)) hpJ

/-- The variable `u` on the quadric is the original weight-zero generator.
@isnad1 id=mem.0h1v.s9.bf70c2a3d91f from=translated src=- shape=2a4809f1 vocab=632bc89a
-/
theorem uG_mem_piece : gX k 2 ∈ gPiece k 0 := by
  simpa [presentationWeight] using gX_mem_piece k 2

/-- The defining equation of `G` in its named generators.
@isnad1 id=eq.0h1v.s9.00b94befb1e1 from=translated src=- shape=f0848b62 vocab=2da2052f
-/
theorem g_relation :
    xG k ^ 2 * gX k 3 - (1 + 2 * gX k 1 * xG k) * gX k 4 -
      gX k 0 * gX k 4 ^ 2 = 0 := by
  simpa [Hstar, xP, xG, gX, map_ofNat] using mk_Hstar k

/-- The quadric equation follows from the actual defining relation of `G`.
@isnad1 id=eq.0h1v.s8.8d467ec1399e from=translated src=- shape=22f485c4 vocab=a5a755a5
-/
theorem g_quadric_relation : xG k * yG k - zG k * (zG k + 1) = 0 := by
  calc
    xG k * yG k - zG k * (zG k + 1) =
      gX k 0 * (xG k ^ 2 * gX k 3 -
        (1 + 2 * gX k 1 * xG k) * gX k 4 - gX k 0 * gX k 4 ^ 2) := by
      unfold yG zG xG
      ring
    _ = 0 := by rw [g_relation k, mul_zero]

/-- Polynomial map implementing the quadric coordinates in `G`.-/
def baseToDegenerationPre : P k 4 →ₐ[k] G k :=
  MvPolynomial.aeval ![xG k, yG k, zG k, gX k 2]

/-- The quadric relation vanishes under the polynomial substitution.
@isnad1 id=eq.0h1v.s9.2534fa280b68 from=translated src=- shape=3f8b2b65 vocab=5cd309a6
-/
theorem baseToDegenerationPre_relation :
    baseToDegenerationPre k (quadricRelation k) = 0 := by
  simpa [baseToDegenerationPre, quadricRelation] using g_quadric_relation k

/-- The canonical algebra homomorphism from the quadric ring into `G`.-/
def baseToDegeneration : B k →ₐ[k] G k :=
  Ideal.Quotient.liftₐ (idealB k) (baseToDegenerationPre k) (by
    intro q hq
    change q ∈ Ideal.span ({quadricRelation k} : Set (P k 4)) at hq
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
    simp [map_mul, baseToDegenerationPre_relation])

/--
@isnad1 id=eq.0h2v.s10.aaec0ea67e05 from=translated src=- shape=f8e55ad3 vocab=8d427fb4
-/
@[simp] theorem baseToDegeneration_mk (q : P k 4) :
    baseToDegeneration k (Ideal.Quotient.mk (idealB k) q) =
      baseToDegenerationPre k q := rfl

/--
@isnad1 id=eq.0h2v.s9.7c7b8423923b from=translated src=- shape=fb1a40e6 vocab=71413f0f
-/
@[simp] theorem baseToDegeneration_bX (i : Fin 4) :
    baseToDegeneration k (bX k i) = ![xG k, yG k, zG k, gX k 2] i := by
  simp [bX, baseToDegeneration_mk, baseToDegenerationPre]

/-- All four polynomial substitution values lie in degree zero.
@isnad1 id=mem.0h2v.s10.4d96d378fdf4 from=translated src=- shape=a9dd2b4f vocab=72e09448
-/
theorem baseToDegenerationPre_X_mem_piece (i : Fin 4) :
    baseToDegenerationPre k (X i) ∈ gPiece k 0 := by
  simp only [baseToDegenerationPre, aeval_X]
  fin_cases i
  · exact xG_mem_piece k
  · exact yG_mem_piece k
  · exact zG_mem_piece k
  · exact uG_mem_piece k

/-- The complete quadric coordinate ring lands in weight zero.
@isnad1 id=mem.0h2v.s10.91621670dc30 from=translated src=- shape=0da1a15c vocab=86c078f0
-/
theorem baseToDegeneration_mem_piece (q : B k) :
    baseToDegeneration k q ∈ gPiece k 0 := by
  refine Quotient.inductionOn q ?_
  intro p
  change baseToDegenerationPre k p ∈ gPiece k 0
  induction p using MvPolynomial.induction_on with
  | C r =>
      simp only [baseToDegenerationPre, aeval_C]
      rw [← (Ideal.Quotient.mkₐ k (idealG k)).commutes r]
      exact mk_mem_gPiece k (isWeightedHomogeneous_C presentationWeight r)
  | add p q hp hq =>
      rw [map_add]
      exact (gPiece k 0).add_mem hp hq
  | mul_X p i hp =>
      rw [map_mul]
      exact mul_mem_gPiece_zero k hp (baseToDegenerationPre_X_mem_piece k i)

/--
@isnad1 id=eq.0h1v.s9.9928d49602b2 from=translated src=- shape=8aa2f371 vocab=d793e645
-/
@[simp] theorem baseToDegeneration_sB :
    baseToDegeneration k (sB k) = gX k 1 := by
  simp only [sB, map_sub, map_mul, map_add, map_pow, baseToDegeneration_bX]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
    yG]
  ring

/--
@isnad1 id=eq.0h1v.s9.feca236292f2 from=translated src=- shape=cf4605cc vocab=0b70d95c
-/
@[simp] theorem baseToDegeneration_f0 :
    baseToDegeneration k (f0 k) = gX k 0 * gX k 3 := by
  simp only [f0, map_sub, map_add, map_pow, baseToDegeneration_bX, baseToDegeneration_sB]
  simp only [Matrix.cons_val_zero, Matrix.cons_val, xG]
  ring

/--
@isnad1 id=eq.0h1v.s9.b89366e612d4 from=translated src=- shape=cf4605cc vocab=959ef48f
-/
@[simp] theorem baseToDegeneration_g0 :
    baseToDegeneration k (g0 k) = gX k 0 * gX k 4 := by
  simp only [g0, map_sub, map_mul, baseToDegeneration_bX, baseToDegeneration_sB]
  simp only [Matrix.cons_val_zero, Matrix.cons_val, zG]
  ring

end StableCoordinate.Obstruction

end

end OAI
