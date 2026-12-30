import Tengoku.NavierStokesEuler.Euler.SolutionDefinitions
import Tengoku.Seed.Analysis.Calculus.ContDiff.Operations

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-! Ordinary spatial smoothness, finite energy, and the pointwise time equation
follow from the independent Comparator solution class. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff Topology

namespace Euler.EulerExistenceAndSmoothnessR3

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {u₀ : ℝ³ → ℝ³} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
  (h : EulerExistenceAndSmoothnessR3 u₀ v p)

include h

/--
@isnad1 id=contdiff.2h4v.s8.0bec11c40796 from=translated src=- shape=22fc28a5 vocab=45e1d14f
-/
theorem velocity_contDiff (t : ℝ) (ht : 0 ≤ t) : ContDiff ℝ ∞ (v · t) := by
  exact h.velocity_smooth.comp_contDiff (contDiff_id.prodMk contDiff_const)
    (fun x => ⟨mem_univ x, ht⟩)

/--
@isnad1 id=contdiff.2h4v.s7.abcfc72b1768 from=translated src=- shape=3d64183a vocab=45e1d14f
-/
theorem pressure_contDiff (t : ℝ) (ht : 0 ≤ t) : ContDiff ℝ ∞ (p · t) := by
  exact h.pressure_smooth.comp_contDiff (contDiff_id.prodMk contDiff_const)
    (fun x => ⟨mem_univ x, ht⟩)

/--
@isnad1 id=memlp.2h4v.s9.3ced92f39abb from=translated src=- shape=4a1066f2 vocab=55823494
-/
theorem velocity_memLp (t : ℝ) (ht : 0 ≤ t) : MemLp (v · t) 2 volume := by
  exact (memLp_norm_iff (h.velocity_contDiff t ht).continuous.aestronglyMeasurable).mp
    (h.integrable t ht)

/--
@isnad1 id=hasderiv.2h5v.s11.e376e67b5113 from=translated src=- shape=1ed61da4 vocab=72390678
-/
theorem pointwise_euler (x : ℝ³) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (v x ·)
      (-fderiv ℝ (v · t) x (v x t) - gradient (p · t) x) t := by
  have hs : ContDiffOn ℝ ∞ (v x ·) (Ici 0) :=
    h.velocity_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun r hr => ⟨mem_univ x, hr⟩)
  have hd : DifferentiableAt ℝ (v x ·) t :=
    (hs.differentiableOn (by simp) t ht.le).differentiableAt (Ici_mem_nhds ht)
  have he := h.euler x t ht.le
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)] at he
  have he' : deriv (v x ·) t =
      -fderiv ℝ (v · t) x (v x t) - gradient (p · t) x := by
    simpa only [sub_eq_add_neg, add_comm] using eq_sub_of_add_eq he
  rw [← he']
  exact hd.hasDerivAt

end Euler.EulerExistenceAndSmoothnessR3
