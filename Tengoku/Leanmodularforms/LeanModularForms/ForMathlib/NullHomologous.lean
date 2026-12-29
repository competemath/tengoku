/-
Copyright (c) 2024. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.GeneralizedWindingNumber
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.CurveUtilities
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.WindingArgDiff

/-!
# Null-Homologous Curves

A closed piecewise C^1 immersion is **null-homologous** in an open set `U` when its image
lies in `U` and its winding number around every point outside `U` is zero. This is the
topological condition required by the generalized residue theorem of Hungerbuhler-Wasem.

## Main definitions

* `IsNullHomologous` -- null-homologous closed piecewise C^1 immersion in an open set.
  Closedness is encoded by `PwC1Immersion x x` (same start and end point).

## Main results

* `isNullHomologous_of_convex` -- every closed piecewise C^1 immersion in a convex open
  set is null-homologous.
* `IsNullHomologous.mono` -- monotonicity: null-homologous in `U` implies null-homologous
  in any superset `V ⊇ U`.
* `IsNullHomologous.closed` -- extract that the underlying path is closed (trivial since
  `x = x`).

## Design notes

We use `PwC1Immersion x x` to encode closedness: since the start and end points
are the same, the path is automatically closed. The `winding_zero` field uses the value
`generalizedWindingNumber` (not the `HasGeneralizedWindingNumber` predicate) because
downstream applications need the actual numerical value `0`.

## References

* K. Hungerbuhler, J. Wasem, *A generalized notion of winding numbers*
-/
namespace Tengoku.Leanmodularforms end Tengoku.Leanmodularforms open Tengoku.Leanmodularforms
open Complex Set Filter Topology MeasureTheory
open scoped Real Interval

noncomputable section

variable {x : ℂ}

/-- A closed piecewise C^1 immersion `gamma` is null-homologous in an open set `U` if:
1. Its image lies in `U`.
2. Its winding number around every point outside `U` is zero.

Closedness is encoded by the type: `PwC1Immersion x x` has the same start and
end point.-/
structure _root_.Tengoku.Leanmodularforms.IsNullHomologous (γ : PwC1Immersion x x) (U : Set ℂ) : Prop where
  /-- The image of `gamma` lies in `U`.-/
  image_subset : ∀ t ∈ Icc (0 : ℝ) 1, γ.toPiecewiseC1Path t ∈ U
  /-- The generalized winding number around every point outside `U` is zero.-/
  winding_zero : ∀ z, z ∉ U →
    generalizedWindingNumber γ.toPiecewiseC1Path z = 0

/-! ### Basic properties -/

/-- Monotonicity: if `gamma` is null-homologous in `U` and `U ⊆ V`, then `gamma` is
null-homologous in `V`.
@isnad1 id=isnullho.2h4v.s5.c96568c64095 from=translated src=- shape=c551f4bc vocab=4a8b44d7
-/
theorem Tengoku.Leanmodularforms.IsNullHomologous.mono {γ : PwC1Immersion x x} {U V : Set ℂ}
    (h : IsNullHomologous γ U) (hUV : U ⊆ V) : IsNullHomologous γ V where
  image_subset t ht := hUV (h.image_subset t ht)
  winding_zero z hz := h.winding_zero z (fun hmem => hz (hUV hmem))

/-! ### Auxiliary lemmas -/

/-- If a piecewise C^1 path avoids a point, there is a positive distance lower bound.
@isnad1 id=ex.1h3v.s7.d4c94f5e0d8f from=translated src=- shape=b630f07b vocab=c436f237
-/
theorem _root_.Tengoku.Leanmodularforms.avoids_delta_bound (γ : PiecewiseC1Path x x) (z₀ : ℂ)
    (h_avoids : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ z₀) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, δ ≤ ‖γ t - z₀‖ := by
  have h_compact : IsCompact (γ.toPath.extend '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image γ.toPath.continuous_extend
  have h_nonempty : (γ.toPath.extend '' Icc (0 : ℝ) 1).Nonempty :=
    ⟨γ.toPath.extend 0, mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)⟩
  have h_not_mem : z₀ ∉ γ.toPath.extend '' Icc (0 : ℝ) 1 :=
    fun ⟨t, ht, heq⟩ => h_avoids t ht heq
  have h_pos : 0 < Metric.infDist z₀ (γ.toPath.extend '' Icc (0 : ℝ) 1) :=
    (h_compact.isClosed.notMem_iff_infDist_pos h_nonempty).mp h_not_mem
  exact ⟨_, h_pos, fun t ht => by
    calc Metric.infDist z₀ _ ≤ dist z₀ (γ.toPath.extend t) :=
          Metric.infDist_le_dist_of_mem (mem_image_of_mem _ ht)
      _ = ‖γ.toPath.extend t - z₀‖ := by rw [Complex.dist_eq, norm_sub_rev]⟩

/-! ### Lipschitz implies bounded image -/

/-- Lipschitz `γ.toPath.extend` on `[0, 1]` has norm bounded by
`‖γ(0)‖ + K`.
@isnad1 id=le.2h4v.s8.794aa956d786 from=translated src=- shape=14e4b2a4 vocab=2df5267e
-/
lemma _root_.Tengoku.Leanmodularforms.lipschitzWith_norm_bound_on_Icc01
    {x : ℂ} {γ : PwC1Immersion x x} {K : NNReal}
    (hLip : LipschitzWith K γ.toPath.extend) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖γ.toPath.extend t‖ ≤ ‖γ.toPath.extend 0‖ + (K : ℝ) := by
  have hd : dist t 0 ≤ 1 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2
  have h_norm_close : ‖γ.toPath.extend t - γ.toPath.extend 0‖ ≤ (K : ℝ) := by
    rw [← dist_eq_norm]
    calc dist (γ.toPath.extend t) (γ.toPath.extend 0)
        ≤ K * dist t 0 := hLip.dist_le_mul _ _
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg _)
      _ = (K : ℝ) := mul_one _
  calc ‖γ.toPath.extend t‖
      = ‖γ.toPath.extend 0 + (γ.toPath.extend t - γ.toPath.extend 0)‖ := by
        congr 1; ring
    _ ≤ ‖γ.toPath.extend 0‖ + ‖γ.toPath.extend t - γ.toPath.extend 0‖ :=
          norm_add_le _ _
    _ ≤ ‖γ.toPath.extend 0‖ + (K : ℝ) := by linarith

/-! ### Norm bound for `γ.contourIntegral (z-w)⁻¹` -/

/-! ### Generalized winding number vanishes for `w` far from γ (Lipschitz form) -/

/-! ### Cocompact form: winding eventually zero from Lipschitz γ -/

/-! ### Full B-1: locally constant near boundary points -/

/-! ### Convex domains -/

end
-- Tengoku: root names of this library moved to Tengoku.Leanmodularforms so they do not collide with other libraries (generated)
