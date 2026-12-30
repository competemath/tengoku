import Tengoku.NavierStokesEuler.NavierStokes.FlatPrimitiveFactor
import Tengoku.NavierStokesEuler.NavierStokes.ParametricFlatFactor
import Tengoku.NavierStokesEuler.NavierStokes.UniformCone
import Tengoku.NavierStokesEuler.NavierStokes.TransportPrimitive
import Tengoku.NavierStokesEuler.NavierStokes.WeightedClasses
import Tengoku.Seed.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Tengoku.Seed.Algebra.Order.Algebra
import Tengoku.Seed.Analysis.Normed.Group.Basic
import Tengoku.Seed.Analysis.Real.Sqrt
import Tengoku.Seed.Data.EReal.Inv
import Tengoku.Seed.Tactic.GCongr

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Uniform flat-weight estimates for radial primitives

The initial coordinate is additive distance from the left endpoint of a fixed
interval `(0,L)`. The constants in the estimates are independent of the point
approaching either endpoint and of any auxiliary shifts in the source.
-/

noncomputable section

namespace NavierStokes.WeightedRadialPrimitive

open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open FlatCutoff

def delta (L x : ℝ) : ℝ := min 1 (min x (L - x))
def zeta (cL cR L x : ℝ) : ℝ := edge cL x * edge cR (L - x)
def weight (cL cR L : ℝ) (m : ℕ) (x : ℝ) : ℝ := zeta cL cR L x / delta L x ^ m
def singleWeight (c : ℝ) (m : ℕ) (x : ℝ) : ℝ := edge c x / x ^ m

/--
@isnad1 id=lt.1h2v.s5.09a132e6378e from=translated src=- shape=d347908d vocab=6ef141c9
-/
theorem delta_pos {L x : ℝ} (hx : x ∈ Ioo 0 L) : 0 < delta L x := by
  exact lt_min zero_lt_one (lt_min hx.1 (sub_pos.mpr hx.2))

/--
@isnad1 id=le.0h2v.s4.a05cc34ee4a9 from=translated src=- shape=aa052b1b vocab=62cc83d7
-/
theorem delta_le_one (L x : ℝ) : delta L x ≤ 1 := min_le_left _ _
/--
@isnad1 id=le.0h2v.s3.c8e470453690 from=translated src=- shape=bf83e09e vocab=62cc83d7
-/
theorem delta_le_left (L x : ℝ) : delta L x ≤ x :=
  (min_le_right _ _).trans (min_le_left _ _)
/--
@isnad1 id=le.0h2v.s4.793a9653679a from=translated src=- shape=895a5e7f vocab=5f55cfa7
-/
theorem delta_le_right (L x : ℝ) : delta L x ≤ L - x :=
  (min_le_right _ _).trans (min_le_right _ _)

/--
@isnad1 id=lt.1h4v.s5.6796a9cce6c1 from=translated src=- shape=1863f42a vocab=12d10b6c
-/
theorem zeta_pos (cL cR : ℝ) {L x : ℝ} (hx : x ∈ Ioo 0 L) : 0 < zeta cL cR L x :=
  mul_pos (edge_pos cL hx.1) (edge_pos cR (sub_pos.mpr hx.2))

/--
@isnad1 id=continuo.2h3v.s5.fd388f5b2ef9 from=translated src=- shape=3577cd8b vocab=82d670f5
-/
theorem zeta_continuous {cL cR : ℝ} (hL : 0 < cL) (hR : 0 < cR) (L : ℝ) :
    Continuous (zeta cL cR L) :=
  (edge_contDiff hL : ContDiff ℝ ∞ _).continuous.mul
    ((edge_contDiff hR : ContDiff ℝ ∞ _).continuous.comp (continuous_const.sub continuous_id))

/--
@isnad1 id=lt.1h5v.s5.831d0193336e from=translated src=- shape=e625cf6d vocab=65f3ef8a
-/
theorem weight_pos (cL cR : ℝ) (m : ℕ) {L x : ℝ} (hx : x ∈ Ioo 0 L) :
    0 < weight cL cR L m x := div_pos (zeta_pos cL cR hx) (pow_pos (delta_pos hx) m)

/--
@isnad1 id=le.1h5v.s5.e386a0200631 from=translated src=- shape=d0e106a0 vocab=12d35f8b
-/
theorem zeta_le_weight (cL cR : ℝ) (m : ℕ) {L x : ℝ} (hx : x ∈ Ioo 0 L) :
    zeta cL cR L x ≤ weight cL cR L m x := by
  apply (le_div_iff₀ (pow_pos (delta_pos hx) m)).mpr
  exact mul_le_of_le_one_right (zeta_pos cL cR hx).le
    (pow_le_one₀ (delta_pos hx).le (delta_le_one L x))

/-- Single-edge monotonicity is proved from the exponential formula.
@isnad1 id=monotone.1h1v.s4.169cbfdfea07 from=translated src=- shape=e217721d vocab=e843b17d
-/
theorem edge_mono {c : ℝ} (hc : 0 ≤ c) : Monotone (edge c) := by
  intro x y hxy
  by_cases hx : x ≤ 0
  · rw [edge_of_nonpos c hx]
    exact edge_nonneg c y
  · have hx0 : 0 < x := lt_of_not_ge hx
    have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
    rw [edge_of_pos c hx0, edge_of_pos c hy0]
    apply Real.exp_le_exp.mpr
    have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
    have hd := div_le_div_of_nonneg_left hc (sq_pos_of_pos hx0) hsq
    simpa only [neg_div] using neg_le_neg hd

/--
@isnad1 id=le.1h2v.s4.2f8df373d361 from=translated src=- shape=c89cfe8b vocab=4197abb4
-/
theorem edge_le_one {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : edge c x ≤ 1 := by
  by_cases hx : x ≤ 0
  · rw [edge_of_nonpos c hx]
    exact zero_le_one
  · rw [edge_of_pos c (lt_of_not_ge hx)]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg x))

/--
@isnad1 id=le.0h3v.s4.81782273e49b from=translated src=- shape=bad53a6c vocab=c5f7c949
-/
theorem singleWeight_nonneg (c : ℝ) (m : ℕ) (x : ℝ) : 0 ≤ singleWeight c m x := by
  by_cases hx : x ≤ 0
  · simp [singleWeight, edge_of_nonpos c hx]
  · exact div_nonneg (edge_nonneg c x) (pow_nonneg (le_of_not_ge hx) m)

/--
@isnad1 id=continuo.1h2v.s4.28fd377ea142 from=translated src=- shape=2fd72f80 vocab=ece2866b
-/
theorem singleWeight_continuous {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Continuous (singleWeight c m) := (edge_div_pow_contDiff hc m : ContDiff ℝ ∞ _).continuous

/-- Compactness of the actual transformed improper integral gives one constant
for the primitive, uniformly down to the flat endpoint.
@isnad1 id=ex.2h3v.s6.52bb7f1d008a from=translated src=- shape=d24851d1 vocab=3c5eca44
-/
theorem single_primitive_uniform {c : ℝ} (hc : 0 < c) (m : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → x ≤ R →
      intervalIntegral (singleWeight c m) 0 x volume ≤ C * singleWeight c m x := by
  have hF : Continuous (FlatPrimitiveFactor.factor c m (fun _ => 1)) :=
    (FlatPrimitiveFactor.factor_contDiff hc m contDiff_const).continuous
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF.continuousOn : ContinuousOn _ (Icc (0 : ℝ) R))
  let C := max C₀ 0
  refine ⟨C * R ^ 3, mul_nonneg (le_max_right _ _) (pow_nonneg hR.le _), ?_⟩
  intro x hx hxR
  have hfac : FlatPrimitiveFactor.factor c m (fun _ => 1) x ≤ C :=
    (le_abs_self _).trans ((hC₀ x ⟨hx.le, hxR⟩).trans (le_max_left _ _))
  have hid : intervalIntegral (singleWeight c m) 0 x volume =
      (singleWeight c m x * x ^ 3) * FlatPrimitiveFactor.factor c m (fun _ => 1) x := by
    unfold singleWeight
    simpa only [FlatPrimitive.primitive, FlatPrimitive.integrand, FlatPrimitive.scale,
      singleWeight, mul_one] using
      FlatPrimitiveFactor.primitive_eq_scale_mul_factor c m (fun _ => 1) hx
  rw [hid]
  calc
    _ ≤ (singleWeight c m x * x ^ 3) * C :=
      mul_le_mul_of_nonneg_left hfac
        (mul_nonneg (singleWeight_nonneg c m x) (pow_nonneg hx.le _))
    _ ≤ (singleWeight c m x * R ^ 3) * C := by
      apply mul_le_mul_of_nonneg_right _ (show 0 ≤ C from le_max_right _ _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxR 3) (singleWeight_nonneg c m x)
    _ = (C * R ^ 3) * singleWeight c m x := by ring

/--
@isnad1 id=eq.1h2v.s5.c526f3a133f1 from=translated src=- shape=09fa2ed4 vocab=20781ac2
-/
theorem delta_left_half {L x : ℝ} (hx : x ≤ L / 2) : delta L x = min 1 x := by
  unfold delta
  rw [min_eq_left (by linarith : x ≤ L - x)]

/-- The two-edge weight on the left half is controlled by two integrable
single-edge weights. This includes all powers of the clipped edge distance.
@isnad1 id=le.3h5v.s6.874ba1bac6db from=translated src=- shape=5b5e381a vocab=97545657
-/
theorem weight_le_left_majorant {cL cR L x : ℝ} (hcR : 0 ≤ cR)
    (m : ℕ) (hx : 0 < x) (hxL : x ≤ L / 2) :
    weight cL cR L m x ≤ singleWeight cL 0 x + singleWeight cL m x := by
  have he : edge cL x * edge cR (L - x) ≤ edge cL x :=
    mul_le_of_le_one_right (edge_nonneg cL x) (edge_le_one hcR _)
  unfold weight zeta
  rw [delta_left_half hxL]
  by_cases hx1 : x ≤ 1
  · rw [min_eq_right hx1]
    exact (div_le_div_of_nonneg_right he (pow_nonneg hx.le m)).trans
      (le_add_of_nonneg_left (singleWeight_nonneg cL 0 x))
  · rw [min_eq_left (le_of_not_ge hx1), one_pow, div_one]
    have h0 : singleWeight cL 0 x = edge cL x := by simp [singleWeight]
    apply he.trans
    rw [h0]
    exact le_add_of_nonneg_right (singleWeight_nonneg cL m x)

/--
@isnad1 id=eq.0h5v.s5.ae00652a2174 from=translated src=- shape=2be95464 vocab=eae8fdb4
-/
theorem weight_reflect (cL cR L : ℝ) (m : ℕ) (x : ℝ) :
    weight cL cR L m (L - x) = weight cR cL L m x := by
  simp only [weight, zeta, delta, sub_sub_cancel, mul_comm, min_comm (L - x) x]

/-- Dividing by the opposite-edge value at the midpoint is a fixed constant,
independent of the variable tending to the left endpoint.
@isnad1 id=le.3h5v.s6.fa07c98ecc84 from=translated src=- shape=5c18bc9e vocab=a4fd2f63
-/
theorem left_single_le_weight {cL cR L x : ℝ} (hcR : 0 ≤ cR)
    (m : ℕ) (hx : 0 < x) (hxL : x ≤ L / 2) :
    singleWeight cL m x ≤ (edge cR (L / 2))⁻¹ * weight cL cR L m x := by
  have hL : 0 < L := by linarith
  have hxi : x ∈ Ioo 0 L := ⟨hx, by linarith⟩
  have hδ : 0 < delta L x := delta_pos hxi
  have he : edge cR (L / 2) ≤ edge cR (L - x) := edge_mono hcR (by linarith)
  have hem : 0 < edge cR (L / 2) := edge_pos cR (half_pos hL)
  have hp : singleWeight cL m x ≤ edge cL x / delta L x ^ m :=
    div_le_div_of_nonneg_left (edge_nonneg cL x) (pow_pos hδ m)
      (pow_le_pow_left₀ hδ.le (delta_le_left L x) m)
  have hr : 1 ≤ edge cR (L - x) / edge cR (L / 2) :=
    (le_div_iff₀ hem).mpr (by simpa using he)
  refine hp.trans ?_
  calc
    edge cL x / delta L x ^ m ≤
        (edge cL x / delta L x ^ m) * (edge cR (L - x) / edge cR (L / 2)) :=
      le_mul_of_one_le_right (div_nonneg (edge_nonneg cL x) (pow_nonneg hδ.le m)) hr
    _ = (edge cR (L / 2))⁻¹ * weight cL cR L m x := by
      unfold weight zeta
      ring

/--
@isnad1 id=le.3h5v.s6.d822f8bc404b from=translated src=- shape=a697eb9f vocab=a4fd2f63
-/
theorem left_base_le_weight {cL cR L x : ℝ} (hcR : 0 ≤ cR)
    (m : ℕ) (hx : 0 < x) (hxL : x ≤ L / 2) :
    singleWeight cL 0 x ≤ (edge cR (L / 2))⁻¹ * weight cL cR L m x := by
  have hxi : x ∈ Ioo 0 L := ⟨hx, by linarith⟩
  have h0 := left_single_le_weight (cL := cL) hcR 0 hx hxL
  have hw : weight cL cR L 0 x ≤ weight cL cR L m x := by
    simpa only [weight, pow_zero, div_one] using zeta_le_weight cL cR m hxi
  exact h0.trans (mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr (edge_nonneg _ _)))

def wholeMajorant (cL cR L : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  singleWeight cL 0 x + singleWeight cL m x +
    (singleWeight cR 0 (L - x) + singleWeight cR m (L - x))

/--
@isnad1 id=le.3h5v.s6.58f7a290eb32 from=translated src=- shape=1f5f0ef4 vocab=3205d27c
-/
theorem weight_le_wholeMajorant {cL cR L x : ℝ} (hcL : 0 ≤ cL) (hcR : 0 ≤ cR)
    (m : ℕ) (hx : x ∈ Ioo 0 L) :
    weight cL cR L m x ≤ wholeMajorant cL cR L m x := by
  by_cases hh : x ≤ L / 2
  · exact (weight_le_left_majorant hcR m hx.1 hh).trans
      (le_add_of_nonneg_right (add_nonneg (singleWeight_nonneg cR 0 _)
        (singleWeight_nonneg cR m _)))
  · have hr := weight_le_left_majorant (cL := cR) hcL m (sub_pos.mpr hx.2)
      (show L - x ≤ L / 2 by linarith)
    rw [weight_reflect] at hr
    exact hr.trans (le_add_of_nonneg_left
      (add_nonneg (singleWeight_nonneg cL 0 _) (singleWeight_nonneg cL m _)))

/--
@isnad1 id=continuo.2h4v.s5.9d187b226f88 from=translated src=- shape=ceab4dd7 vocab=bcb222b4
-/
theorem wholeMajorant_continuous {cL cR : ℝ} (hcL : 0 < cL) (hcR : 0 < cR)
    (L : ℝ) (m : ℕ) : Continuous (wholeMajorant cL cR L m) :=
  ((singleWeight_continuous hcL 0).add (singleWeight_continuous hcL m)).add
    (((singleWeight_continuous hcR 0).add (singleWeight_continuous hcR m)).comp
      (continuous_const.sub continuous_id))

/-- A single global bound for the weighted envelope on the whole finite shell.
@isnad1 id=ex.2h4v.s6.5a961a7027e5 from=translated src=- shape=db4ce204 vocab=1d2b1ec5
-/
theorem weight_uniform_bound {cL cR : ℝ} (hcL : 0 < cL) (hcR : 0 < cR)
    (L : ℝ) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ Ioo (0 : ℝ) L, weight cL cR L m x ≤ D := by
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((wholeMajorant_continuous hcL hcR L m).continuousOn :
      ContinuousOn _ (Icc (0 : ℝ) L))
  refine ⟨max D 0, le_max_right _ _, ?_⟩
  intro x hx
  exact (weight_le_wholeMajorant hcL.le hcR.le m hx).trans
    ((le_abs_self _).trans ((hD x ⟨hx.1.le, hx.2.le⟩).trans (le_max_left _ _)))

/--
@isnad1 id=ex.3h4v.s6.12c229295141 from=translated src=- shape=897681a5 vocab=ccce3835
-/
theorem middle_weight_lower_bound {cL cR L ρ : ℝ}
    (hcL : 0 < cL) (hcR : 0 < cR) (hρ : 0 < ρ) :
    ∃ d : ℝ, 0 < d ∧ ∀ m : ℕ, ∀ x ∈ Icc ρ (L - ρ), d ≤ weight cL cR L m x := by
  obtain ⟨d, hd, hb⟩ := UniformCone.positive_uniform_margin isCompact_Icc
    (zeta_continuous hcL hcR L).continuousOn
    (fun x (hx : x ∈ Icc ρ (L - ρ)) => zeta_pos cL cR
      (show x ∈ Ioo 0 L from ⟨lt_of_lt_of_le hρ hx.1, by linarith [hx.2]⟩))
  refine ⟨d, hd, ?_⟩
  intro m x hx
  exact (hb x hx).trans (zeta_le_weight cL cR m
    ⟨lt_of_lt_of_le hρ hx.1, by linarith [hx.2]⟩)

section Integrals

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The left inverse estimate is uniform at the endpoint, with no loss of
the polynomial edge exponent. It applies to arbitrary Banach-valued sources.
@isnad1 id=ex.3h5v.s7.5db38d8dc26f from=translated src=- shape=30c7f2bb vocab=f2e0c9c3
-/
theorem left_primitive_uniform
    {cL cR L : ℝ} (hcL : 0 < cL) (hcR : 0 < cR) (hL : 0 < L) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ → V) (A : ℝ), 0 ≤ A →
      (∀ s ∈ Ioo (0 : ℝ) L, ‖f s‖ ≤ A * weight cL cR L m s) →
      ∀ x : ℝ, 0 < x → x ≤ L / 2 →
        ‖intervalIntegral f 0 x volume‖ ≤ K * A * weight cL cR L m x := by
  obtain ⟨K₀, hK₀, hb₀⟩ := single_primitive_uniform hcL 0 (half_pos hL)
  obtain ⟨Kₘ, hKₘ, hbₘ⟩ := single_primitive_uniform hcL m (half_pos hL)
  let R := (edge cR (L / 2))⁻¹
  have hR : 0 ≤ R := inv_nonneg.mpr (edge_nonneg _ _)
  refine ⟨(K₀ + Kₘ) * R, mul_nonneg (add_nonneg hK₀ hKₘ) hR, ?_⟩
  intro f A hA hf x hx hxL
  let g : ℝ → ℝ := fun s => A * (singleWeight cL 0 s + singleWeight cL m s)
  have hgc : Continuous g :=
    continuous_const.mul ((singleWeight_continuous hcL 0).add (singleWeight_continuous hcL m))
  have hgn : ∀ s, 0 ≤ g s := fun s => mul_nonneg hA
    (add_nonneg (singleWeight_nonneg cL 0 s) (singleWeight_nonneg cL m s))
  have hbound : ∀ᵐ s ∂volume.restrict (uIoc 0 x), ‖f s‖ ≤ g s := by
    rw [uIoc_of_le hx.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsL : s < L := by linarith [hs.2]
    exact (hf s ⟨hs.1, hsL⟩).trans (mul_le_mul_of_nonneg_left
      (weight_le_left_majorant hcR.le m hs.1 (hs.2.trans hxL)) hA)
  have hi := intervalIntegral.norm_integral_le_abs_of_norm_le hbound (hgc.intervalIntegrable 0 x)
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg_of_forall hx.le hgn)] at hi
  calc
    ‖intervalIntegral f 0 x volume‖ ≤ intervalIntegral g 0 x volume := hi
    _ = A * (intervalIntegral (singleWeight cL 0) 0 x volume +
        intervalIntegral (singleWeight cL m) 0 x volume) := by
      dsimp only [g]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((singleWeight_continuous hcL 0).intervalIntegrable 0 x)
          ((singleWeight_continuous hcL m).intervalIntegrable 0 x)]
    _ ≤ A * (K₀ * singleWeight cL 0 x + Kₘ * singleWeight cL m x) :=
      mul_le_mul_of_nonneg_left (add_le_add (hb₀ x hx hxL) (hbₘ x hx hxL)) hA
    _ ≤ A * (K₀ * (R * weight cL cR L m x) + Kₘ * (R * weight cL cR L m x)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (left_base_le_weight hcR.le m hx hxL) hK₀)
          (mul_le_mul_of_nonneg_left (left_single_le_weight hcR.le m hx hxL) hKₘ)) hA
    _ = (K₀ + Kₘ) * R * A * weight cL cR L m x := by ring

/-- Reflection gives the corresponding endpoint-uniform right inverse bound.
@isnad1 id=ex.3h5v.s7.db57985bd46b from=translated src=- shape=7dcdaeaf vocab=f2e0c9c3
-/
theorem right_primitive_uniform
    {cL cR L : ℝ} (hcL : 0 < cL) (hcR : 0 < cR) (hL : 0 < L) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ → V) (A : ℝ), 0 ≤ A →
      (∀ s ∈ Ioo (0 : ℝ) L, ‖f s‖ ≤ A * weight cL cR L m s) →
      ∀ x : ℝ, L / 2 ≤ x → x < L →
        ‖intervalIntegral f x L volume‖ ≤ K * A * weight cL cR L m x := by
  obtain ⟨K, hK, hb⟩ := left_primitive_uniform (V := V) hcR hcL hL m
  refine ⟨K, hK, ?_⟩
  intro f A hA hf x hxL hx
  have hg : ∀ s ∈ Ioo (0 : ℝ) L,
      ‖f (L - s)‖ ≤ A * weight cR cL L m s := by
    intro s hs
    have h := hf (L - s) ⟨sub_pos.mpr hs.2, by linarith [hs.1]⟩
    simpa only [weight_reflect] using h
  have h := hb (fun s => f (L - s)) A hA hg (L - x) (sub_pos.mpr hx) (by linarith)
  simpa only [intervalIntegral.integral_comp_sub_left, sub_sub_cancel, sub_zero,
    weight_reflect] using h

/-- Uniform total and partial mass bounds on the finite shell. Endpoint values
of the source are immaterial to this Lebesgue-integral statement.
@isnad1 id=ex.3h5v.s7.8e0b1c9fe60d from=translated src=- shape=76b38021 vocab=ad8f100b
-/
theorem interval_primitive_uniform
    {cL cR L : ℝ} (hcL : 0 < cL) (hcR : 0 < cR) (hL : 0 < L) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : ℝ → V) (A : ℝ), 0 ≤ A →
      (∀ s ∈ Ioo (0 : ℝ) L, ‖f s‖ ≤ A * weight cL cR L m s) →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ L →
        ‖intervalIntegral f a b volume‖ ≤ D * A := by
  obtain ⟨D, hD, hb⟩ := weight_uniform_bound hcL hcR L m
  refine ⟨D * L, mul_nonneg hD hL.le, ?_⟩
  intro f A hA hf a b ha hab hbL
  have hbound : ∀ s ∈ Ioo a b, ‖f s‖ ≤ A * D := by
    intro s hs
    have hsi : s ∈ Ioo 0 L := ⟨lt_of_le_of_lt ha hs.1, lt_of_lt_of_le hs.2 hbL⟩
    exact (hf s hsi).trans (mul_le_mul_of_nonneg_left (hb s hsi) hA)
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  have hi := norm_setIntegral_le_of_norm_le_const
    (by simp only [Real.volume_Ioo, ENNReal.ofReal_lt_top] : volume (Ioo a b) < ⊤) hbound
  rw [Real.volume_real_Ioo_of_le hab] at hi
  calc
    _ ≤ (A * D) * (b - a) := hi
    _ ≤ (A * D) * L := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA hD)
    _ = (D * L) * A := by ring

def compactPrimitive (χ : ℝ → ℝ) (f : ℝ → V) (L x : ℝ) : V :=
  intervalIntegral f 0 x volume - χ x • intervalIntegral f 0 L volume

/-- The actual compactified primitive preserves the same two-edge weighted
envelope. The cutoff is only required to have two plateaus and remain bounded;
no monotonicity of the weight or inverse estimate is assumed.
@isnad1 id=ex.8h7v.s8.1c13f74a7c67 from=translated src=- shape=c86cad08 vocab=fb8324a5
-/
theorem compact_primitive_uniform
    {cL cR L ρ : ℝ} (hcL : 0 < cL) (hcR : 0 < cR) (hL : 0 < L)
    (hρ : 0 < ρ) (hρL : ρ ≤ L / 2) (m : ℕ) (χ : ℝ → ℝ)
    (hχ : ∀ x, |χ x| ≤ 1)
    (hleft : ∀ x, x ≤ ρ → χ x = 0)
    (hright : ∀ x, L - ρ ≤ x → χ x = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ → V), Continuous f → ∀ A : ℝ, 0 ≤ A →
      (∀ s ∈ Ioo (0 : ℝ) L, ‖f s‖ ≤ A * weight cL cR L m s) →
      ∀ x ∈ Ioo (0 : ℝ) L,
        ‖compactPrimitive χ f L x‖ ≤ K * A * weight cL cR L m x := by
  obtain ⟨KL, hKL, hbL⟩ := left_primitive_uniform (V := V) hcL hcR hL m
  obtain ⟨KR, hKR, hbR⟩ := right_primitive_uniform (V := V) hcL hcR hL m
  obtain ⟨D, hD, hbD⟩ := interval_primitive_uniform (V := V) hcL hcR hL m
  obtain ⟨d, hd, hbd⟩ := middle_weight_lower_bound (L := L) hcL hcR hρ
  let KM : ℝ := 2 * D / d
  have hKM : 0 ≤ KM := div_nonneg (by positivity) hd.le
  let K : ℝ := KL + KR + KM
  have hKKL : KL ≤ K := by dsimp [K]; linarith
  have hKKR : KR ≤ K := by dsimp [K]; linarith
  have hKKM : KM ≤ K := by dsimp [K]; linarith
  refine ⟨K, le_trans hKL hKKL, ?_⟩
  intro f hfc A hA hf x hx
  have hw := (weight_pos cL cR m hx).le
  by_cases hl : x ≤ ρ
  · simp only [compactPrimitive, hleft x hl, zero_smul, sub_zero]
    exact (hbL f A hA hf x hx.1 (hl.trans hρL)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKKL hA) hw)
  · by_cases hr : L - ρ ≤ x
    · have heq : compactPrimitive χ f L x = -intervalIntegral f x L volume := by
        simp only [compactPrimitive, hright x hr, one_smul]
        rw [intervalIntegral.integral_interval_sub_left (hfc.intervalIntegrable 0 x)
          (hfc.intervalIntegrable 0 L), intervalIntegral.integral_symm]
      rw [heq, norm_neg]
      exact (hbR f A hA hf x (by linarith) hx.2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKKR hA) hw)
    · have hxd : d ≤ weight cL cR L m x := hbd m x ⟨le_of_not_ge hl, le_of_not_ge hr⟩
      have hp := hbD f A hA hf 0 x le_rfl hx.1.le hx.2.le
      have ht := hbD f A hA hf 0 L le_rfl hL.le le_rfl
      have hn : ‖compactPrimitive χ f L x‖ ≤ 2 * D * A := by
        calc
          _ ≤ ‖intervalIntegral f 0 x volume‖ + ‖χ x • intervalIntegral f 0 L volume‖ := norm_sub_le _ _
          _ ≤ D * A + 1 * (D * A) := by
            rw [norm_smul, Real.norm_eq_abs]
            exact add_le_add hp (mul_le_mul (hχ x) ht (norm_nonneg _) zero_le_one)
          _ = 2 * D * A := by ring
      have hm : 2 * D * A ≤ KM * A * weight cL cR L m x := by
        calc
          _ = KM * A * d := by dsimp [KM]; field_simp
          _ ≤ KM * A * weight cL cR L m x := mul_le_mul_of_nonneg_left hxd (mul_nonneg hKM hA)
      exact (hn.trans hm).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKKM hA) hw)

end Integrals

/-! ### Pullback to logarithmic edge distances on a fixed positive annulus -/

def logLength (a b : ℝ) : ℝ := Real.log (b / a)
def logPosition (a X : ℝ) : ℝ := Real.log (X / a)
def logWeight (cL cR a b : ℝ) (m : ℕ) (X : ℝ) : ℝ :=
  weight cL cR (logLength a b) m (logPosition a X)

/--
@isnad1 id=lt.2h2v.s5.60728d05458e from=translated src=- shape=ef926fc7 vocab=8e7f2c11
-/
theorem logLength_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) : 0 < logLength a b :=
  Real.log_pos ((one_lt_div ha).mpr hab)

/--
@isnad1 id=mem.2h3v.s5.0be51a97050f from=translated src=- shape=3ae683c0 vocab=e7be6c93
-/
theorem logPosition_mem {a b X : ℝ} (ha : 0 < a) (hX : X ∈ Ioo a b) :
    logPosition a X ∈ Ioo 0 (logLength a b) := by
  exact ⟨Real.log_pos ((one_lt_div ha).mpr hX.1),
    Real.log_lt_log (div_pos (lt_trans ha hX.1) ha) (div_lt_div_of_pos_right hX.2 ha)⟩

/--
@isnad1 id=eq.2h3v.s5.5c65c5ffe9b7 from=translated src=- shape=4da72e18 vocab=eb1aaf47
-/
theorem log_remaining {a b X : ℝ} (ha : 0 < a) (hX : X ∈ Ioo a b) :
    logLength a b - logPosition a X = Real.log (b / X) := by
  have hx := lt_trans ha hX.1
  have hb := lt_trans hx hX.2
  simp only [logLength, logPosition, Real.log_div hb.ne' ha.ne', Real.log_div hx.ne' ha.ne',
    Real.log_div hb.ne' hx.ne']
  ring

/-- The weight is exactly the manuscript's two logarithmic-edge exponential,
with its clipped inverse-edge power.
@isnad1 id=eq.2h6v.s7.f5f3d1f7332a from=translated src=- shape=8cdd3c27 vocab=2e023b34
-/
theorem logWeight_formula {a b X : ℝ} (ha : 0 < a) (hX : X ∈ Ioo a b)
    (cL cR : ℝ) (m : ℕ) :
    logWeight cL cR a b m X =
      Real.exp (-cL / (Real.log (X / a)) ^ 2 - cR / (Real.log (b / X)) ^ 2) /
        (min 1 (min (Real.log (X / a)) (Real.log (b / X)))) ^ m := by
  have hp := logPosition_mem ha hX
  rw [logWeight, weight, zeta, delta, edge_of_pos cL hp.1,
    edge_of_pos cR (sub_pos.mpr hp.2), log_remaining ha hX]
  rw [← Real.exp_add]
  simp only [logPosition, neg_div, sub_eq_add_neg]

def expCoordinate (a s : ℝ) : ℝ := a * Real.exp s

/--
@isnad1 id=eq.2h2v.s5.612035aca629 from=translated src=- shape=8c24ddd9 vocab=859582d5
-/
theorem expCoordinate_logPosition {a X : ℝ} (ha : 0 < a) (hX : 0 < X) :
    expCoordinate a (logPosition a X) = X := by
  unfold expCoordinate logPosition
  rw [Real.exp_log (div_pos hX ha)]
  field_simp

/--
@isnad1 id=eq.1h2v.s4.c1df05b97fec from=translated src=- shape=eb0f5b30 vocab=859582d5
-/
theorem logPosition_expCoordinate {a : ℝ} (ha : 0 < a) (s : ℝ) :
    logPosition a (expCoordinate a s) = s := by
  unfold logPosition expCoordinate
  have h : a * Real.exp s / a = Real.exp s := by field_simp
  rw [h, Real.log_exp]

/--
@isnad1 id=mem.3h3v.s5.6c1d93856128 from=translated src=- shape=117f1a77 vocab=9fde6e89
-/
theorem expCoordinate_mem {a b s : ℝ} (ha : 0 < a) (hab : a < b)
    (hs : s ∈ Ioo 0 (logLength a b)) : expCoordinate a s ∈ Ioo a b := by
  have hb := lt_trans ha hab
  have hlo : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs.1
  have hhi : Real.exp s < b / a := by
    have h := Real.exp_lt_exp.mpr hs.2
    simpa only [logLength, Real.exp_log (div_pos hb ha)] using h
  constructor
  · unfold expCoordinate
    nlinarith
  · unfold expCoordinate
    have h := (lt_div_iff₀ ha).mp hhi
    simpa only [mul_comm] using h

section LogIntegrals

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def expPullback (a : ℝ) (f : ℝ → V) (s : ℝ) : V :=
  expCoordinate a s • f (expCoordinate a s)

/-- Actual change of variables, including the radial integration Jacobian.
@isnad1 id=eq.1h5v.s6.2bcc80ba24d4 from=translated src=- shape=f032408b vocab=9a6dfca1
-/
theorem expPullback_integral (a : ℝ) (f : ℝ → V) (hf : Continuous f) (l r : ℝ) :
    intervalIntegral (expPullback a f) l r volume =
      intervalIntegral f (expCoordinate a l) (expCoordinate a r) volume := by
  have hd : ∀ s ∈ uIcc l r, HasDerivAt (expCoordinate a) (expCoordinate a s) s :=
    fun s _ => (Real.hasDerivAt_exp s).const_mul a
  exact intervalIntegral.integral_deriv_smul_comp hd
    (continuous_const.mul Real.continuous_exp).continuousOn hf

/--
@isnad1 id=le.5h9v.s7.8ec18609d3ca from=translated src=- shape=9ff211f0 vocab=16e1f8fc
-/
theorem expPullback_bound {a b cL cR A : ℝ} (ha : 0 < a) (hab : a < b)
    (m : ℕ) (f : ℝ → V) (_hA : 0 ≤ A)
    (hf : ∀ X ∈ Ioo a b, ‖f X‖ ≤ A * logWeight cL cR a b m X) :
    ∀ s ∈ Ioo 0 (logLength a b),
      ‖expPullback a f s‖ ≤ (b * A) * weight cL cR (logLength a b) m s := by
  intro s hs
  have hX := expCoordinate_mem ha hab hs
  have hXpos := lt_trans ha hX.1
  have hbpos := lt_trans ha hab
  unfold expPullback
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hXpos]
  have h := mul_le_mul hX.2.le (hf _ hX) (norm_nonneg _) hbpos.le
  simpa only [logWeight, logPosition_expCoordinate ha s, mul_assoc] using h

/-- Left logarithmic-edge estimate in the original positive radial variable.
The extra constant is only the fixed upper radial endpoint b.
@isnad1 id=ex.4h6v.s7.2e42075435a2 from=translated src=- shape=7cf502ff vocab=84390fc1
-/
theorem log_left_primitive_uniform
    {a b cL cR : ℝ} (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ → V), Continuous f → ∀ A : ℝ, 0 ≤ A →
      (∀ X ∈ Ioo a b, ‖f X‖ ≤ A * logWeight cL cR a b m X) →
      ∀ X ∈ Ioo a b, logPosition a X ≤ logLength a b / 2 →
        ‖intervalIntegral f a X volume‖ ≤ K * A * logWeight cL cR a b m X := by
  obtain ⟨K, hK, hbound⟩ := left_primitive_uniform (V := V) hcL hcR (logLength_pos ha hab) m
  refine ⟨K * b, mul_nonneg hK (lt_trans ha hab).le, ?_⟩
  intro f hfc A hA hf X hX hhalf
  have hx := logPosition_mem ha hX
  have h := hbound (expPullback a f) (b * A) (mul_nonneg (lt_trans ha hab).le hA)
    (expPullback_bound ha hab m f hA hf) (logPosition a X) hx.1 hhalf
  rw [expPullback_integral a f hfc,
    expCoordinate_logPosition ha (lt_trans ha hX.1)] at h
  simpa only [expCoordinate, Real.exp_zero, mul_one, logWeight, mul_assoc] using h

/-- Right logarithmic-edge estimate in the original positive radial variable.
@isnad1 id=ex.4h6v.s7.aae57bda8342 from=translated src=- shape=05426c87 vocab=84390fc1
-/
theorem log_right_primitive_uniform
    {a b cL cR : ℝ} (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ → V), Continuous f → ∀ A : ℝ, 0 ≤ A →
      (∀ X ∈ Ioo a b, ‖f X‖ ≤ A * logWeight cL cR a b m X) →
      ∀ X ∈ Ioo a b, logLength a b / 2 ≤ logPosition a X →
        ‖intervalIntegral f X b volume‖ ≤ K * A * logWeight cL cR a b m X := by
  obtain ⟨K, hK, hbound⟩ := right_primitive_uniform (V := V) hcL hcR (logLength_pos ha hab) m
  refine ⟨K * b, mul_nonneg hK (lt_trans ha hab).le, ?_⟩
  intro f hfc A hA hf X hX hhalf
  have hx := logPosition_mem ha hX
  have h := hbound (expPullback a f) (b * A) (mul_nonneg (lt_trans ha hab).le hA)
    (expPullback_bound ha hab m f hA hf) (logPosition a X) hhalf hx.2
  have htop : expCoordinate a (logLength a b) = b := expCoordinate_logPosition ha (lt_trans ha hab)
  rw [expPullback_integral a f hfc, expCoordinate_logPosition ha (lt_trans ha hX.1), htop] at h
  simpa only [logWeight, mul_assoc] using h

/-- The entire weighted source has uniformly bounded mass on the positive
annulus. This also bounds every interior subinterval.
@isnad1 id=ex.4h6v.s7.8eae59f6d83c from=translated src=- shape=535955f8 vocab=7531787e
-/
theorem log_interval_primitive_uniform
    {a b cL cR : ℝ} (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : ℝ → V) (A : ℝ), 0 ≤ A →
      (∀ X ∈ Ioo a b, ‖f X‖ ≤ A * logWeight cL cR a b m X) →
      ∀ l r : ℝ, a ≤ l → l ≤ r → r ≤ b →
        ‖intervalIntegral f l r volume‖ ≤ D * A := by
  obtain ⟨D, hD, hbound⟩ := weight_uniform_bound hcL hcR (logLength a b) m
  refine ⟨D * (b - a), mul_nonneg hD (sub_pos.mpr hab).le, ?_⟩
  intro f A hA hf l r hal hlr hrb
  have hb : ∀ X ∈ Ioo l r, ‖f X‖ ≤ A * D := by
    intro X hX
    have hXi : X ∈ Ioo a b := ⟨hal.trans_lt hX.1, hX.2.trans_le hrb⟩
    exact (hf X hXi).trans
      (mul_le_mul_of_nonneg_left (hbound _ (logPosition_mem ha hXi)) hA)
  rw [intervalIntegral.integral_of_le hlr, integral_Ioc_eq_integral_Ioo]
  have hi := norm_setIntegral_le_of_norm_le_const
    (by simp only [Real.volume_Ioo, ENNReal.ofReal_lt_top] : volume (Ioo l r) < ⊤) hb
  rw [Real.volume_real_Ioo_of_le hlr] at hi
  calc
    _ ≤ (A * D) * (r - l) := hi
    _ ≤ (A * D) * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA hD)
    _ = (D * (b - a)) * A := by ring

def logCompactPrimitive (χ : ℝ → ℝ) (f : ℝ → V) (a b X : ℝ) : V :=
  intervalIntegral f a X volume - χ (logPosition a X) • intervalIntegral f a b volume

/-- The compactified primitive preserves the explicit logarithmic two-edge
weight uniformly on the whole positive annulus.
@isnad1 id=ex.9h8v.s8.f4f1b505a105 from=translated src=- shape=50c9b7de vocab=d910ea80
-/
theorem log_compact_primitive_uniform
    {a b cL cR ρ : ℝ} (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR)
    (hρ : 0 < ρ) (hρL : ρ ≤ logLength a b / 2) (m : ℕ) (χ : ℝ → ℝ)
    (hχ : ∀ x, |χ x| ≤ 1)
    (hleft : ∀ x, x ≤ ρ → χ x = 0)
    (hright : ∀ x, logLength a b - ρ ≤ x → χ x = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ → V), Continuous f → ∀ A : ℝ, 0 ≤ A →
      (∀ X ∈ Ioo a b, ‖f X‖ ≤ A * logWeight cL cR a b m X) →
      ∀ X ∈ Ioo a b,
        ‖logCompactPrimitive χ f a b X‖ ≤ K * A * logWeight cL cR a b m X := by
  obtain ⟨K, hK, hbound⟩ := compact_primitive_uniform (V := V) hcL hcR (logLength_pos ha hab)
    hρ hρL m χ hχ hleft hright
  refine ⟨K * b, mul_nonneg hK (lt_trans ha hab).le, ?_⟩
  intro f hfc A hA hf X hX
  have hgp : Continuous (expPullback a f) :=
    (continuous_const.mul Real.continuous_exp).smul
      (hfc.comp (continuous_const.mul Real.continuous_exp))
  have h := hbound (expPullback a f) hgp (b * A) (mul_nonneg (lt_trans ha hab).le hA)
    (expPullback_bound ha hab m f hA hf) (logPosition a X) (logPosition_mem ha hX)
  have htop : expCoordinate a (logLength a b) = b := expCoordinate_logPosition ha (lt_trans ha hab)
  unfold compactPrimitive at h
  rw [expPullback_integral a f hfc, expPullback_integral a f hfc,
    expCoordinate_logPosition ha (lt_trans ha hX.1), htop] at h
  simpa only [logCompactPrimitive, logWeight, expCoordinate, Real.exp_zero, mul_one,
    mul_assoc] using h

end LogIntegrals

/-! ### Physical cutoffs and auxiliary shifts -/

section PhysicalIntegrals

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def radialCompactPrimitive (χ : ℝ → ℝ) (f : ℝ → V) (a b X : ℝ) : V :=
  intervalIntegral f a X volume - χ X • intervalIntegral f a b volume

/-- Any fixed pair of interior physical plateau thresholds gives positive
logarithmic collars. This derives the collars from the endpoints.
@isnad1 id=ex.6h5v.s7.9f7d2f35775c from=translated src=- shape=5776fcdb vocab=a86bd690
-/
theorem exists_log_plateau_width
    {a b c d : ℝ} (ha : 0 < a) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (χ : ℝ → ℝ) (hleft : ∀ X, X ≤ c → χ X = 0)
    (hright : ∀ X, d ≤ X → χ X = 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ logLength a b / 2 ∧
      (∀ s, s ≤ ρ → χ (expCoordinate a s) = 0) ∧
      (∀ s, logLength a b - ρ ≤ s → χ (expCoordinate a s) = 1) := by
  have hab : a < b := hac.trans (hcd.trans hdb)
  have hc := logPosition_mem ha (show c ∈ Ioo a b from ⟨hac, hcd.trans hdb⟩)
  have hd := logPosition_mem ha (show d ∈ Ioo a b from ⟨hac.trans hcd, hdb⟩)
  let ρ := min (logPosition a c) (min (logLength a b - logPosition a d) (logLength a b / 2))
  have hρ : 0 < ρ := lt_min hc.1 (lt_min (sub_pos.mpr hd.2) (half_pos (logLength_pos ha hab)))
  have hρc : ρ ≤ logPosition a c := min_le_left _ _
  have hρd : ρ ≤ logLength a b - logPosition a d :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hρL : ρ ≤ logLength a b / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ, hρ, hρL, ?_, ?_⟩
  · intro s hs
    apply hleft
    calc
      expCoordinate a s ≤ expCoordinate a (logPosition a c) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hs.trans hρc)) ha.le
      _ = c := expCoordinate_logPosition ha (ha.trans hac)
  · intro s hs
    apply hright
    calc
      d = expCoordinate a (logPosition a d) := (expCoordinate_logPosition ha (ha.trans (hac.trans hcd))).symm
      _ ≤ expCoordinate a s :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ha.le

/-- The cutoff can be specified directly in the physical radial coordinate.
No logarithmic cutoff regularity or assumed inverse bound is required.
@isnad1 id=ex.9h9v.s8.5772f4bb6b5b from=translated src=- shape=716210fb vocab=db6aca55
-/
theorem radial_compact_primitive_uniform
    {a b c d cL cR : ℝ} (ha : 0 < a) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hcL : 0 < cL) (hcR : 0 < cR) (m : ℕ) (χ : ℝ → ℝ)
    (hχ : ∀ X, |χ X| ≤ 1)
    (hleft : ∀ X, X ≤ c → χ X = 0) (hright : ∀ X, d ≤ X → χ X = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ → V), Continuous f → ∀ A : ℝ, 0 ≤ A →
      (∀ X ∈ Ioo a b, ‖f X‖ ≤ A * logWeight cL cR a b m X) →
      ∀ X ∈ Ioo a b,
        ‖radialCompactPrimitive χ f a b X‖ ≤ K * A * logWeight cL cR a b m X := by
  obtain ⟨ρ, hρ, hρL, hl, hr⟩ := exists_log_plateau_width ha hac hcd hdb χ hleft hright
  obtain ⟨K, hK, hbound⟩ := log_compact_primitive_uniform (V := V) ha (hac.trans (hcd.trans hdb))
    hcL hcR hρ hρL m (fun s => χ (expCoordinate a s)) (fun s => hχ _) hl hr
  refine ⟨K, hK, ?_⟩
  intro f hfc A hA hf X hX
  have h := hbound f hfc A hA hf X hX
  simpa only [logCompactPrimitive, radialCompactPrimitive,
    expCoordinate_logPosition ha (ha.trans hX.1)] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A source slice along the actual affine shifted radial characteristic.-/
def radialSlice (M : ℝ) (v : E) (f : ℝ × E → V) (z : ℝ × E) (s : ℝ) : V :=
  f (s, z.2 + (M * (s - z.1)) • v)

omit [NormedSpace ℝ V] in
/--
@isnad1 id=continuo.1h6v.s6.3a0823f84aff from=translated src=- shape=807c9caf vocab=fbf262c5
-/
theorem radialSlice_continuous {f : ℝ × E → V} (hf : Continuous f)
    (M : ℝ) (v : E) (z : ℝ × E) : Continuous (radialSlice M v f z) := by
  exact hf.comp (continuous_id.prodMk
    (continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).smul continuous_const)))

/-- Auxiliary translation does not change a radial bound that is uniform in
the auxiliary variable. Constants are independent of M, v, and the base point.
@isnad1 id=ex.9h10v.s8.47a0255bbf17 from=translated src=- shape=7c7673fc vocab=a6e36a00
-/
theorem shifted_radial_compact_primitive_uniform
    {a b c d cL cR : ℝ} (ha : 0 < a) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hcL : 0 < cL) (hcR : 0 < cR) (m : ℕ) (χ : ℝ → ℝ)
    (hχ : ∀ X, |χ X| ≤ 1)
    (hleft : ∀ X, X ≤ c → χ X = 0) (hright : ∀ X, d ≤ X → χ X = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℝ) (v : E) (f : ℝ × E → V), Continuous f →
      ∀ A : ℝ, 0 ≤ A →
      (∀ X ∈ Ioo a b, ∀ Y : E, ‖f (X, Y)‖ ≤ A * logWeight cL cR a b m X) →
      ∀ z : ℝ × E, z.1 ∈ Ioo a b →
        ‖radialCompactPrimitive χ (radialSlice M v f z) a b z.1‖ ≤
          K * A * logWeight cL cR a b m z.1 := by
  obtain ⟨K, hK, hbound⟩ := radial_compact_primitive_uniform (V := V)
    ha hac hcd hdb hcL hcR m χ hχ hleft hright
  refine ⟨K, hK, ?_⟩
  intro M v f hfc A hA hf z hz
  exact hbound (radialSlice M v f z) (radialSlice_continuous hfc M v z) A hA
    (fun X hX => hf X hX _) z.1 hz

end PhysicalIntegrals

/-! ### The actual transport operator -/

section Transport

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/--
@isnad1 id=eq.2h9v.s6.b96746867c22 from=translated src=- shape=b780457c vocab=f2ac8743
-/
theorem compactIntegral_eq_radialCompactPrimitive
    {a b M : ℝ} {v : E} {f : ℝ × E → V} (χ : ℝ → ℝ)
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) :
    TransportPrimitive.compactIntegral χ M v f z =
      radialCompactPrimitive χ (radialSlice M v f z) a b z.1 := by
  rw [TransportPrimitive.compactIntegral,
    TransportPrimitive.pastIntegral_eq_radialInterval hf hs,
    TransportPrimitive.totalIntegral_eq_radialInterval hf hs]
  rfl

/-- A uniform weighted inverse bound for the manuscript's actual shifted,
compactified transport primitive. All shifts are quantified after the constant.
@isnad1 id=ex.9h10v.s8.9cf0edfc32e9 from=translated src=- shape=bab16ca0 vocab=09db48f1
-/
theorem transport_compact_primitive_uniform
    {a b c d cL cR : ℝ} (ha : 0 < a) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hcL : 0 < cL) (hcR : 0 < cR) (m : ℕ) (χ : ℝ → ℝ)
    (hχ : ∀ X, |χ X| ≤ 1)
    (hleft : ∀ X, X ≤ c → χ X = 0) (hright : ∀ X, d ≤ X → χ X = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℝ) (v : E) (f : ℝ × E → V), Continuous f →
      RadialAlias.RadiallySupported a b f → ∀ A : ℝ, 0 ≤ A →
      (∀ X ∈ Ioo a b, ∀ Y : E, ‖f (X, Y)‖ ≤ A * logWeight cL cR a b m X) →
      ∀ z : ℝ × E, z.1 ∈ Ioo a b →
        ‖TransportPrimitive.compactIntegral χ M v f z‖ ≤
          K * A * logWeight cL cR a b m z.1 := by
  obtain ⟨K, hK, hbound⟩ := shifted_radial_compact_primitive_uniform (E := E) (V := V)
    ha hac hcd hdb hcL hcR m χ hχ hleft hright
  refine ⟨K, hK, ?_⟩
  intro M v f hf hs A hA hb z hz
  rw [compactIntegral_eq_radialCompactPrimitive χ hf hs]
  exact hbound M v f hf A hA hb z hz

/-- The cutoff itself is the explicit smooth transition constructed in
`TransportPrimitive`; there is no cutoff-existence hypothesis.
@isnad1 id=ex.4h7v.s8.d0be44d2b4c2 from=translated src=- shape=c6706947 vocab=9cc00bcf
-/
theorem canonical_transport_compact_uniform
    {a b cL cR : ℝ} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℝ) (v : E) (f : ℝ × E → V), Continuous f →
      RadialAlias.RadiallySupported a b f → ∀ A : ℝ, 0 ≤ A →
      (∀ X ∈ Ioo a b, ∀ Y : E, ‖f (X, Y)‖ ≤ A * logWeight cL cR a b m X) →
      ∀ z : ℝ × E, z.1 ∈ Ioo a b →
        ‖TransportPrimitive.compactIntegral (TransportPrimitive.interiorCutoff a b) M v f z‖ ≤
          K * A * logWeight cL cR a b m z.1 := by
  apply transport_compact_primitive_uniform ha
    (c := (2 * a + b) / 3) (d := (a + 2 * b) / 3)
    (by linarith) (by linarith) (by linarith) hcL hcR m
  · intro X
    have h := TransportPrimitive.cutoff_mem_Icc ((2 * a + b) / 3) ((a + 2 * b) / 3) X
    exact (abs_of_nonneg h.1).le.trans h.2
  · exact fun X hX => TransportPrimitive.interiorCutoff_zero hab hX
  · exact fun X hX => TransportPrimitive.interiorCutoff_one hab hX

/-- The uncorrected past primitive obeys the left weighted estimate uniformly
in every auxiliary shift.
@isnad1 id=ex.4h7v.s8.11f3cfca3c60 from=translated src=- shape=d0acdd95 vocab=5605a031
-/
theorem transport_past_left_uniform
    {a b cL cR : ℝ} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℝ) (v : E) (f : ℝ × E → V), Continuous f →
      RadialAlias.RadiallySupported a b f → ∀ A : ℝ, 0 ≤ A →
      (∀ X ∈ Ioo a b, ∀ Y : E, ‖f (X, Y)‖ ≤ A * logWeight cL cR a b m X) →
      ∀ z : ℝ × E, z.1 ∈ Ioo a b → logPosition a z.1 ≤ logLength a b / 2 →
        ‖TransportPrimitive.pastIntegral M v f z‖ ≤ K * A * logWeight cL cR a b m z.1 := by
  obtain ⟨K, hK, hb⟩ := log_left_primitive_uniform (V := V) ha hab hcL hcR m
  refine ⟨K, hK, ?_⟩
  intro M v f hf hs A hA hbound z hz hzhalf
  rw [TransportPrimitive.pastIntegral_eq_radialInterval hf hs]
  exact hb (radialSlice M v f z) (radialSlice_continuous hf M v z) A hA
    (fun X hX => hbound X hX _) z.1 hz hzhalf

/-- The future primitive obeys the right weighted estimate.
@isnad1 id=ex.4h7v.s8.d7bd2e3a6140 from=translated src=- shape=96c2e218 vocab=204f303b
-/
theorem transport_future_right_uniform
    {a b cL cR : ℝ} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℝ) (v : E) (f : ℝ × E → V), Continuous f →
      RadialAlias.RadiallySupported a b f → ∀ A : ℝ, 0 ≤ A →
      (∀ X ∈ Ioo a b, ∀ Y : E, ‖f (X, Y)‖ ≤ A * logWeight cL cR a b m X) →
      ∀ z : ℝ × E, z.1 ∈ Ioo a b → logLength a b / 2 ≤ logPosition a z.1 →
        ‖TransportPrimitive.futureIntegral M v f z‖ ≤ K * A * logWeight cL cR a b m z.1 := by
  obtain ⟨K, hK, hb⟩ := log_right_primitive_uniform (V := V) ha hab hcL hcR m
  refine ⟨K, hK, ?_⟩
  intro M v f hf hs A hA hbound z hz hzhalf
  rw [TransportPrimitive.futureIntegral_eq_radialInterval hf hs]
  exact hb (radialSlice M v f z) (radialSlice_continuous hf M v z) A hA
    (fun X hX => hbound X hX _) z.1 hz hzhalf

/-- A common bound for past and total mass, uniform in every shift and in the
point in the annulus. It is used only on a compact interior collar.
@isnad1 id=ex.4h7v.s8.509c451ccb8e from=translated src=- shape=0b86dcab vocab=889cc128
-/
theorem transport_mass_uniform
    {a b cL cR : ℝ} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (M : ℝ) (v : E) (f : ℝ × E → V), Continuous f →
      RadialAlias.RadiallySupported a b f → ∀ A : ℝ, 0 ≤ A →
      (∀ X ∈ Ioo a b, ∀ Y : E, ‖f (X, Y)‖ ≤ A * logWeight cL cR a b m X) →
      ∀ z : ℝ × E, z.1 ∈ Ioo a b →
        ‖TransportPrimitive.pastIntegral M v f z‖ ≤ D * A ∧
        ‖TransportPrimitive.totalIntegral M v f z‖ ≤ D * A := by
  obtain ⟨D, hD, hb⟩ := log_interval_primitive_uniform (V := V) ha hab hcL hcR m
  refine ⟨D, hD, ?_⟩
  intro M v f hf hs A hA hbound z hz
  have hsource : ∀ X ∈ Ioo a b,
      ‖radialSlice M v f z X‖ ≤ A * logWeight cL cR a b m X := fun X hX => hbound X hX _
  rw [TransportPrimitive.pastIntegral_eq_radialInterval hf hs,
    TransportPrimitive.totalIntegral_eq_radialInterval hf hs]
  exact ⟨hb _ A hA hsource a z.1 le_rfl hz.1.le hz.2.le,
    hb _ A hA hsource a b le_rfl hab.le le_rfl⟩

private theorem iteratedFDeriv_eq_of_eventuallyEq
    {f g : ℝ × E → V} {z : ℝ × E} (h : f =ᶠ[𝓝 z] g) (j : ℕ) :
    iteratedFDeriv ℝ j f z = iteratedFDeriv ℝ j g z := by
  have hw : f =ᶠ[𝓝[Set.univ] z] g := by simpa only [nhdsWithin_univ] using h
  simpa only [iteratedFDerivWithin_univ] using hw.iteratedFDerivWithin_eq h.self_of_nhds j

/-- On an open left logarithmic collar, every actual derivative of the
compactified operator equals the corresponding derivative of the past integral.
@isnad1 id=eq.4h10v.s8.a59a9e669ef3 from=translated src=- shape=d9ed53ee vocab=c3be2ad4
-/
theorem compact_jet_eq_past_on_left
    {a M ρ : ℝ} {v : E} {f : ℝ × E → V} {χ : ℝ → ℝ}
    (ha : 0 < a) (hleft : ∀ s, s ≤ ρ → χ (expCoordinate a s) = 0)
    (z : ℝ × E) (hz : 0 < z.1) (hzρ : logPosition a z.1 < ρ) (j : ℕ) :
    iteratedFDeriv ℝ j (TransportPrimitive.compactIntegral χ M v f) z =
      iteratedFDeriv ℝ j (TransportPrimitive.pastIntegral M v f) z := by
  apply iteratedFDeriv_eq_of_eventuallyEq (j := j)
  have hp : ∀ᶠ y : ℝ × E in 𝓝 z, 0 < y.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds hz)
  have hinner : ContinuousAt (fun y : ℝ × E => y.1 / a) z :=
    (continuous_fst.div_const a).continuousAt
  have hlog : ContinuousAt (fun y : ℝ × E => logPosition a y.1) z :=
    hinner.log (div_ne_zero hz.ne' ha.ne')
  have hl : ∀ᶠ y : ℝ × E in 𝓝 z, logPosition a y.1 < ρ :=
    hlog.eventually (gt_mem_nhds hzρ)
  filter_upwards [hp, hl] with y hyp hyl
  have hc : χ y.1 = 0 := by
    simpa only [expCoordinate_logPosition ha hyp] using hleft (logPosition a y.1) hyl.le
  simp only [TransportPrimitive.compactIntegral, hc, zero_smul, sub_zero]

/-- On an open right logarithmic collar the compactified operator equals
the negative future integral, including all its actual derivatives.
@isnad1 id=eq.6h11v.s9.48da48f98315 from=translated src=- shape=fe6ed179 vocab=622d4f9b
-/
theorem compact_jet_eq_neg_future_on_right
    {a b M ρ : ℝ} {v : E} {f : ℝ × E → V} {χ : ℝ → ℝ}
    (ha : 0 < a) (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f)
    (hright : ∀ s, logLength a b - ρ ≤ s → χ (expCoordinate a s) = 1)
    (z : ℝ × E) (hz : 0 < z.1) (hzρ : logLength a b - ρ < logPosition a z.1) (j : ℕ) :
    iteratedFDeriv ℝ j (TransportPrimitive.compactIntegral χ M v f) z =
      -iteratedFDeriv ℝ j (TransportPrimitive.futureIntegral M v f) z := by
  have heq : TransportPrimitive.compactIntegral χ M v f =ᶠ[𝓝 z]
      -TransportPrimitive.futureIntegral M v f := by
    have hp : ∀ᶠ y : ℝ × E in 𝓝 z, 0 < y.1 :=
      continuous_fst.continuousAt.eventually (lt_mem_nhds hz)
    have hinner : ContinuousAt (fun y : ℝ × E => y.1 / a) z :=
      (continuous_fst.div_const a).continuousAt
    have hlog : ContinuousAt (fun y : ℝ × E => logPosition a y.1) z :=
      hinner.log (div_ne_zero hz.ne' ha.ne')
    have hr : ∀ᶠ y : ℝ × E in 𝓝 z, logLength a b - ρ < logPosition a y.1 :=
      hlog.eventually (lt_mem_nhds hzρ)
    filter_upwards [hp, hr] with y hyp hyr
    have hc : χ y.1 = 1 := by
      simpa only [expCoordinate_logPosition ha hyp] using hright (logPosition a y.1) hyr.le
    exact TransportPrimitive.compactIntegral_eq_neg_future hf hs y hc
  rw [iteratedFDeriv_eq_of_eventuallyEq heq j, iteratedFDeriv_neg_apply]

variable [CompleteSpace V]

end Transport

/-! ### The manuscript's all-jet mean class on a concrete annulus -/

section LogStrip

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A concrete `StripData`: the radial domain and both weights are explicit;
the only inputs beyond the annulus are the positive band scales.-/
noncomputable def logStripData (a b cL cR : ℝ) (ha : 0 < a)
    (hcL : 0 < cL) (hcR : 0 < cR) (ε S : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hS : ∀ n, 1 ≤ S n) :
    WeightedClasses.StripData (ℝ × E) where
  domain := Prod.fst ⁻¹' Ioo a b
  isOpen_domain := isOpen_Ioo.preimage continuous_fst
  epsilon := ε
  epsilon_pos := hε
  epsilon_le_one := hεone
  slow := S
  one_le_slow := hS
  delta := fun z => delta (logLength a b) (logPosition a z.1)
  delta_pos := fun _ hz => delta_pos (logPosition_mem ha hz)
  zeta := fun z => zeta cL cR (logLength a b) (logPosition a z.1)
  zeta_smooth := by
    have hlog : ContDiffOn ℝ ∞ (fun z : ℝ × E => logPosition a z.1)
        (Prod.fst ⁻¹' Ioo a b) :=
      (contDiffOn_fst.div_const a).log (fun z hz => div_ne_zero (ha.trans hz.1).ne' ha.ne')
    exact ((edge_contDiff hcL : ContDiff ℝ ∞ _).comp_contDiffOn hlog).mul
      ((edge_contDiff hcR : ContDiff ℝ ∞ _).comp_contDiffOn (contDiffOn_const.sub hlog))
  zeta_nonneg := fun _ hz => (zeta_pos cL cR (logPosition_mem ha hz)).le

/-- On the concrete strip, the library majorant is exactly a band amplitude
times the explicit logarithmic radial weight.
@isnad1 id=eq.7h12v.s8.e23601eee218 from=translated src=- shape=c663f541 vocab=4dd655c9
-/
theorem logStrip_majorant_eq
    {a b cL cR : ℝ} (ha : 0 < a) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε S : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hS : ∀ n, 1 ≤ S n)
    (α C : ℝ) (p n : ℕ) (z : ℝ × E) (hz : z.1 ∈ Ioo a b) :
    WeightedClasses.majorant (logStripData a b cL cR ha hcL hcR ε S hε hεone hS)
      (fun _ y => (logStripData a b cL cR ha hcL hcR ε S hε hεone hS).zeta y) α C p n z =
      (C * (ε n) ^ α * (S n) ^ p) * logWeight cL cR a b p z.1 := by
  have hi : 1 ≤ (delta (logLength a b) (logPosition a z.1))⁻¹ :=
    (one_le_inv₀ (delta_pos (logPosition_mem ha hz))).mpr (delta_le_one _ _)
  simp only [WeightedClasses.majorant, WeightedClasses.StripData.growth, logStripData,
    max_eq_right hi, mul_pow, inv_pow, logWeight, weight, div_eq_mul_inv]
  ring

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

end LogStrip

end NavierStokes.WeightedRadialPrimitive
