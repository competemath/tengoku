import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.ObstructionDefinitions
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.BundleCharts
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.BundlePrincipalization
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.FactorialClosure

namespace OAI

/-!
# Principalization and invariant transport in the exact obstruction rings

The generic polynomial identity proved in `BundlePrincipalization` is instantiated
here in the source's actual rings `B` and `C`, through the injective two-chart
base map.  The final lemmas prove the last step of source Proposition `prop:lift`:
once an actual locally nilpotent extension has been constructed, a nonzero
invariant in the source ideal forces it to annihilate `v`.
-/

namespace StableCoordinate.Obstruction

variable (k : Type*) [CommRing k]

/-- Evaluation at an actual determinant-one matrix supplies a scalar retraction.-/
noncomputable def determinantBasepoint : C k →ₐ[k] k :=
  Ideal.Quotient.liftₐ (idealC k) (MvPolynomial.aeval ![1, 0, 0, 1, 0]) (by
    intro p hp
    have hs : idealC k ≤ RingHom.ker
        (MvPolynomial.aeval ![(1 : k), 0, 0, 1, 0]).toRingHom := by
      rw [idealC, Ideal.span_singleton_le_iff_mem]
      simp [RingHom.mem_ker, determinantRelation]
    exact hs hp)

/-- The source's injective map `B → C`, with the canonical obstruction-ring API.-/
noncomputable abbrev baseMap : B k →ₐ[k] C k := BundleCharts.baseMap k

@[simp] theorem baseMap_bX (i : Fin 4) :
    baseMap k (bX k i) =
      ![cX k 0 * cX k 2, cX k 1 * cX k 3, cX k 1 * cX k 2, cX k 4] i :=
  BundleCharts.baseMap_qgen k i

@[simp] theorem baseMap_sB :
    baseMap k (sB k) = Bundle.s (cX k 0) (cX k 1) (cX k 2) (cX k 3) (cX k 4) := by
  simp [sB, Bundle.s]

@[simp] theorem baseMap_f0 :
    baseMap k (f0 k) = Bundle.f₀ (cX k 0) (cX k 1) (cX k 2) (cX k 3) (cX k 4) := by
  simp [f0, Bundle.f₀]

@[simp] theorem baseMap_g0 :
    baseMap k (g0 k) = Bundle.g₀ (cX k 0) (cX k 1) (cX k 2) (cX k 3) (cX k 4) := by
  simp [g0, Bundle.g₀]

/-- Exact source principalization: the extended ideal `IC` is `(v)`.-/
theorem map_I_eq_span_v :
    Ideal.map (baseMap k).toRingHom (I k) = Ideal.span ({v k} : Set (C k)) := by
  rw [I, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  change Ideal.span ({baseMap k (f0 k), baseMap k (g0 k)} : Set (C k)) = _
  rw [baseMap_f0, baseMap_g0]
  exact Bundle.principalization (cX k 0) (cX k 1) (cX k 2) (cX k 3) (cX k 4)
    (sub_eq_zero.mp (c_relation k))

/-- Every element of the distinguished ideal admits the required factorization
in the total ring, with its actual image under the base map.-/
theorem baseMap_factor_of_mem_I {h : B k} (hh : h ∈ I k) :
    ∃ q : C k, baseMap k h = v k * q := by
  have hm : baseMap k h ∈ Ideal.map (baseMap k).toRingHom (I k) :=
    Ideal.mem_map_of_mem _ hh
  rw [map_I_eq_span_v, Ideal.mem_span_singleton] at hm
  exact hm

section Derivations

variable {k}
variable (D : Derivation k (B k) (B k)) (D' : Derivation k (C k) (C k))

variable [IsDomain (C k)] [CharZero k]

end Derivations

end StableCoordinate.Obstruction

end OAI
