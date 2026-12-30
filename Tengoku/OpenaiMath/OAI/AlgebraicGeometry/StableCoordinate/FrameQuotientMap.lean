import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.FrameLiftUniqueness
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.ObstructionDefinitions
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.BundleCharts

namespace OAI

/-!
# Actual determinant-quotient maps from frames

A determinant frame in a commutative `k`-algebra, together with an image of
`u`, gives an actual algebra homomorphism from the exact source ring
`k[a,d,b,c,u]/(ac-bd-1)`.  This is the quotient-map construction needed when a
normalized polynomial frame is turned into a lifted additive action.
-/

noncomputable section

namespace StableCoordinate.FrameLift

open MvPolynomial

variable {k S T : Type*} [CommRing k] [CommRing S] [CommRing T]
  [Algebra k S] [Algebra k T]

/-- Evaluation on the five independent determinant-presentation variables.-/
def Frame.polynomialMap (F : Frame S) (u : S) : Obstruction.P k 5 →ₐ[k] S :=
  MvPolynomial.aeval ![F.a, F.d, F.b, F.c, u]

/-- Every determinant frame satisfies the exact source relation.
@isnad1 id=eq.0h4v.s7.ba0d33912f86 from=translated src=- shape=334ac10d vocab=c5981780
-/
theorem Frame.polynomialMap_relation (F : Frame S) (u : S) :
    F.polynomialMap (k := k) u (Obstruction.determinantRelation k) = 0 := by
  simpa [Frame.polynomialMap, Obstruction.determinantRelation] using
    sub_eq_zero.mpr F.determinant

/-- The determinant relation generates an ideal in the kernel of evaluation.
@isnad1 id=le.0h4v.s8.bf42e28a28cf from=translated src=- shape=67a2635e vocab=9211ac47
-/
theorem Frame.ideal_le_ker_polynomialMap (F : Frame S) (u : S) :
    Obstruction.idealC k ≤ RingHom.ker (F.polynomialMap (k := k) u).toRingHom := by
  rw [Obstruction.idealC, Ideal.span_singleton_le_iff_mem]
  exact F.polynomialMap_relation u

/-- The actual map out of the source determinant quotient induced by a frame.
The image of the fifth coordinate `u` is arbitrary and independently specified.-/
def Frame.quotientMap (F : Frame S) (u : S) : Obstruction.C k →ₐ[k] S :=
  Ideal.Quotient.liftₐ (Obstruction.idealC k) (F.polynomialMap u)
    (fun _ hp => F.ideal_le_ker_polynomialMap u hp)

/--
@isnad1 id=eq.0h5v.s8.4cf39061b6bd from=translated src=- shape=2f490723 vocab=010efb6e
-/
@[simp] theorem Frame.quotientMap_cX (F : Frame S) (u : S) (i : Fin 5) :
    F.quotientMap (k := k) u (Obstruction.cX k i) = ![F.a, F.d, F.b, F.c, u] i := by
  change F.polynomialMap u (X i) = _
  simp [Frame.polynomialMap]

/--
@isnad1 id=eq.0h4v.s8.83404540b9bb from=translated src=- shape=1435b901 vocab=2c2c0fb4
-/
@[simp] theorem Frame.quotientMap_a (F : Frame S) (u : S) :
    F.quotientMap (k := k) u (Obstruction.cX k 0) = F.a := by simp

/--
@isnad1 id=eq.0h4v.s8.32eda45a29de from=translated src=- shape=1435b901 vocab=8c7bec0c
-/
@[simp] theorem Frame.quotientMap_d (F : Frame S) (u : S) :
    F.quotientMap (k := k) u (Obstruction.cX k 1) = F.d := by simp

/--
@isnad1 id=eq.0h4v.s8.f68b8f7ee6bc from=translated src=- shape=1435b901 vocab=f6c06048
-/
@[simp] theorem Frame.quotientMap_b (F : Frame S) (u : S) :
    F.quotientMap (k := k) u (Obstruction.cX k 2) = F.b := by simp

/--
@isnad1 id=eq.0h4v.s8.d48add6024fc from=translated src=- shape=1435b901 vocab=01b1d56d
-/
@[simp] theorem Frame.quotientMap_c (F : Frame S) (u : S) :
    F.quotientMap (k := k) u (Obstruction.cX k 3) = F.c := by simp

/--
@isnad1 id=eq.0h4v.s8.5d1dbfe6fb83 from=translated src=- shape=275f634b vocab=c3d40243
-/
@[simp] theorem Frame.quotientMap_u (F : Frame S) (u : S) :
    F.quotientMap (k := k) u (Obstruction.cX k 4) = u := by simp

/-- Maps from the concrete determinant quotient are determined by all five
coordinate images.
@isnad1 id=eq.1h4v.s10.ea3b1f338a5d from=translated src=- shape=43703b5a vocab=6b6fc6bc
-/
theorem determinant_algHom_ext {φ ψ : Obstruction.C k →ₐ[k] S}
    (h : ∀ i : Fin 5, φ (Obstruction.cX k i) = ψ (Obstruction.cX k i)) : φ = ψ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  exact h

/-- The canonical determinant frame in the exact quotient.-/
def sourceFrame (k : Type*) [CommRing k] : Frame (Obstruction.C k) where
  a := Obstruction.cX k 0
  d := Obstruction.cX k 1
  b := Obstruction.cX k 2
  c := Obstruction.cX k 3
  determinant := sub_eq_zero.mp (Obstruction.c_relation k)

/-- Each algebra map gives its frame of coordinate images.-/
def frameOfHom (φ : Obstruction.C k →ₐ[k] S) : Frame S :=
  (sourceFrame k).map φ.toRingHom

/--
@isnad1 id=eq.0h3v.s8.2e784cffada6 from=translated src=- shape=3e29de5c vocab=ef2ee71d
-/
@[simp] theorem frameOfHom_a (φ : Obstruction.C k →ₐ[k] S) :
    (frameOfHom φ).a = φ (Obstruction.cX k 0) := rfl
/--
@isnad1 id=eq.0h3v.s8.c2e450eb5614 from=translated src=- shape=3e29de5c vocab=fdd87e6f
-/
@[simp] theorem frameOfHom_d (φ : Obstruction.C k →ₐ[k] S) :
    (frameOfHom φ).d = φ (Obstruction.cX k 1) := rfl
/--
@isnad1 id=eq.0h3v.s8.8c5933c39a2c from=translated src=- shape=3e29de5c vocab=5440ffe7
-/
@[simp] theorem frameOfHom_b (φ : Obstruction.C k →ₐ[k] S) :
    (frameOfHom φ).b = φ (Obstruction.cX k 2) := rfl
/--
@isnad1 id=eq.0h3v.s8.93ce8c0e64f3 from=translated src=- shape=3e29de5c vocab=9e6a4583
-/
@[simp] theorem frameOfHom_c (φ : Obstruction.C k →ₐ[k] S) :
    (frameOfHom φ).c = φ (Obstruction.cX k 3) := rfl

/--
@isnad1 id=eq.0h1v.s9.814849f22b13 from=translated src=- shape=39a06541 vocab=b0a5246e
-/
@[simp] theorem quotientMap_sourceFrame :
    (sourceFrame k).quotientMap (Obstruction.cX k 4) = AlgHom.id k (Obstruction.C k) := by
  apply determinant_algHom_ext
  intro i
  fin_cases i <;> simp [sourceFrame]

/-- Naturality of the quotient-map construction under a target algebra map.
@isnad1 id=eq.0h6v.s8.71beddefdf76 from=translated src=- shape=1a0d3f15 vocab=11e90eb4
-/
theorem Frame.quotientMap_natural (F : Frame S) (u : S) (φ : S →ₐ[k] T) :
    φ.comp (F.quotientMap u) = (F.map φ.toRingHom).quotientMap (φ u) := by
  apply determinant_algHom_ext
  intro i
  fin_cases i <;> simp [Frame.map]

/--
@isnad1 id=eq.0h3v.s9.a613b61ef773 from=translated src=- shape=9d0e2fdd vocab=246fabb1
-/
@[simp] theorem quotientMap_frameOfHom (φ : Obstruction.C k →ₐ[k] S) :
    (frameOfHom φ).quotientMap (φ (Obstruction.cX k 4)) = φ := by
  apply determinant_algHom_ext
  intro i
  fin_cases i <;> simp

/-- Equality of the determinant frame and the fifth-coordinate image gives
actual equality of quotient algebra homomorphisms.
@isnad1 id=eq.2h4v.s10.d70ee9d377f0 from=translated src=- shape=e20932f9 vocab=2c3905ad
-/
theorem determinant_algHom_ext_frame {φ ψ : Obstruction.C k →ₐ[k] S}
    (hF : frameOfHom φ = frameOfHom ψ)
    (hu : φ (Obstruction.cX k 4) = ψ (Obstruction.cX k 4)) : φ = ψ := by
  rw [← quotientMap_frameOfHom φ, ← quotientMap_frameOfHom ψ, hF, hu]

/-- Algebra maps from the quadric quotient are determined by its four generators.
@isnad1 id=eq.1h4v.s10.25db00185ac3 from=translated src=- shape=43703b5a vocab=0de67276
-/
theorem quadric_algHom_ext {φ ψ : Obstruction.B k →ₐ[k] S}
    (h : ∀ i : Fin 4, φ (Obstruction.bX k i) = ψ (Obstruction.bX k i)) : φ = ψ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  exact h

/-- The existing bundle base map with the canonical source quotient aliases.-/
def sourceBaseMap (k : Type*) [CommRing k] : Obstruction.B k →ₐ[k] Obstruction.C k :=
  BundleCharts.baseMap k

/-- The already-constructed base map, expressed in the canonical source names.
@isnad1 id=eq.0h2v.s9.5ba27d713274 from=translated src=- shape=77a6fffd vocab=5b91110b
-/
@[simp] theorem baseMap_bX (i : Fin 4) :
    sourceBaseMap k (Obstruction.bX k i) =
      ![Obstruction.cX k 0 * Obstruction.cX k 2,
        Obstruction.cX k 1 * Obstruction.cX k 3,
        Obstruction.cX k 1 * Obstruction.cX k 2, Obstruction.cX k 4] i :=
  BundleCharts.baseMap_qgen k i

/-- A frame lying over the four images of a base map gives an actual extension
of that base map to the determinant quotient.
@isnad1 id=eq.4h5v.s10.8d3218b4f161 from=translated src=- shape=417afc58 vocab=dcb61b6e
-/
theorem Frame.quotientMap_comp_baseMap (F : Frame S) (u : S)
    (φ : Obstruction.B k →ₐ[k] S)
    (hx : F.a * F.b = φ (Obstruction.bX k 0))
    (hy : F.d * F.c = φ (Obstruction.bX k 1))
    (hz : F.d * F.b = φ (Obstruction.bX k 2))
    (hu : u = φ (Obstruction.bX k 3)) :
    (F.quotientMap u).comp (sourceBaseMap k) = φ := by
  apply quadric_algHom_ext
  intro i
  fin_cases i
  · simpa [AlgHom.comp_apply, baseMap_bX] using hx
  · simpa [AlgHom.comp_apply, baseMap_bX] using hy
  · simpa [AlgHom.comp_apply, baseMap_bX] using hz
  · simpa [AlgHom.comp_apply, baseMap_bX] using hu

/-- Restriction to the source base records exactly the three frame products
and the independent coordinate `u`.
@isnad1 id=iff.0h4v.s10.311bb2d1713f from=translated src=- shape=09093622 vocab=538c7e1b
-/
theorem comp_baseMap_eq_iff {φ ψ : Obstruction.C k →ₐ[k] S} :
    φ.comp (sourceBaseMap k) = ψ.comp (sourceBaseMap k) ↔
      SameBase (frameOfHom φ) (frameOfHom ψ) ∧
      φ (Obstruction.cX k 4) = ψ (Obstruction.cX k 4) := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simpa [AlgHom.comp_apply, baseMap_bX] using AlgHom.congr_fun h (Obstruction.bX k 0)
    · simpa [AlgHom.comp_apply, baseMap_bX] using AlgHom.congr_fun h (Obstruction.bX k 1)
    · simpa [AlgHom.comp_apply, baseMap_bX] using AlgHom.congr_fun h (Obstruction.bX k 2)
    · simpa [AlgHom.comp_apply, baseMap_bX] using AlgHom.congr_fun h (Obstruction.bX k 3)
  · rintro ⟨⟨hx, hy, hz⟩, hu⟩
    apply quadric_algHom_ext
    intro i
    fin_cases i
    · simpa [AlgHom.comp_apply, baseMap_bX] using hx
    · simpa [AlgHom.comp_apply, baseMap_bX] using hy
    · simpa [AlgHom.comp_apply, baseMap_bX] using hz
    · simpa [AlgHom.comp_apply, baseMap_bX] using hu

/-- Normalized polynomial maps of the determinant quotient are unique over
the same base map.  This is an actual equality of algebra homomorphisms.
@isnad1 id=eq.2h5v.s10.2577227e9572 from=translated src=- shape=d8f77274 vocab=ff97d4fc
-/
theorem normalized_quotientMap_unique {R σ : Type*} [CommRing R] [Algebra k R]
    [IsReduced R] {φ ψ : Obstruction.C k →ₐ[k] MvPolynomial σ R}
    (hbase : φ.comp (sourceBaseMap k) = ψ.comp (sourceBaseMap k))
    (hzero : (frameOfHom φ).map MvPolynomial.constantCoeff =
      (frameOfHom ψ).map MvPolynomial.constantCoeff) : φ = ψ := by
  obtain ⟨hF, hu⟩ := comp_baseMap_eq_iff.mp hbase
  exact determinant_algHom_ext_frame (normalized_polynomial_unique hF hzero) hu

end StableCoordinate.FrameLift

end

end OAI
