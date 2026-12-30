import Tengoku.NavierStokesEuler.NavierStokes.GaussianEnvelope
import Tengoku.NavierStokesEuler.NavierStokes.SmoothCutoffs
import Tengoku.NavierStokesEuler.NavierStokes.WeightedRadialPrimitive
import Tengoku.NavierStokesEuler.NavierStokes.WeightedClasses
import Tengoku.NavierStokesEuler.NavierStokes.PhysicalGraphBounds

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# The actual Gaussian slot-cutoff errors

The profile is a constructed smooth bump, with the plateau and support radii
from Section 8.2.  No error field is set to zero: local vanishing on the plateau,
the Gaussian bound off that plateau, and higher Leibniz estimates are used.
-/

noncomputable section

namespace NavierStokes.GaussianTailFlat

open Set Filter Function
open scoped ContDiff Topology BigOperators

private theorem nat_le_infty (m : ℕ) : (m : WithTop ℕ∞) ≤ ∞ :=
  ENat.natCast_le_of_coe_top_le_withTop le_rfl m

/-- The fixed profile has plateau radius `1/5` and support radius `1/3`.-/
noncomputable def profileBump : ContDiffBump (1 / 2 : ℝ) where
  rIn := 1 / 5
  rOut := 1 / 3
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def profile : ℝ → ℝ := profileBump

/--
@isnad1 id=contdiff.0h0v.s5.e75c20c81527 from=translated src=- shape=3cea26be vocab=438df2fb
-/
theorem profile_contDiff : ContDiff ℝ ∞ profile := profileBump.contDiff

/--
@isnad1 id=mem.0h1v.s4.979fd2d0c4ff from=translated src=- shape=828ff9db vocab=0632f929
-/
theorem profile_mem_Icc (v : ℝ) : profile v ∈ Icc (0 : ℝ) 1 :=
  ⟨profileBump.nonneg, profileBump.le_one⟩

/--
@isnad1 id=eq.1h1v.s6.e5c87ae7e299 from=translated src=- shape=e1c2f7e1 vocab=e6d30229
-/
theorem profile_one {v : ℝ} (hv : |v - 1 / 2| ≤ 1 / 5) : profile v = 1 := by
  apply profileBump.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq, profileBump] using hv

/--
@isnad1 id=eq.1h1v.s6.586be4a39d0e from=translated src=- shape=5bd87243 vocab=e6d30229
-/
theorem profile_zero {v : ℝ} (hv : 1 / 3 ≤ |v - 1 / 2|) : profile v = 0 := by
  apply profileBump.zero_of_le_dist
  simpa [Real.dist_eq, profileBump] using hv

/--
@isnad1 id=eventual.1h1v.s6.f8b008a55221 from=translated src=- shape=e93393c7 vocab=67990312
-/
theorem profile_eventually_one {v : ℝ} (hv : |v - 1 / 2| < 1 / 5) :
    profile =ᶠ[𝓝 v] fun _ => 1 := by
  apply profileBump.eventuallyEq_one_of_mem_ball
  simpa [Metric.mem_ball, Real.dist_eq, profileBump] using hv

/--
@isnad1 id=eventual.1h1v.s6.401b03b4984d from=translated src=- shape=c964ea51 vocab=67990312
-/
theorem profile_eventually_zero {v : ℝ} (hv : 1 / 3 < |v - 1 / 2|) :
    profile =ᶠ[𝓝 v] fun _ => 0 := by
  apply notMem_tsupport_iff_eventuallyEq.mp
  change v ∉ tsupport (profileBump : ℝ → ℝ)
  rw [profileBump.tsupport_eq]
  simpa [Metric.mem_closedBall, Real.dist_eq, profileBump] using (not_le.mpr hv)

/--
@isnad1 id=le.0h1v.s7.e89a67d687ed from=translated src=- shape=7ede3607 vocab=99fccf9a
-/
theorem profile_iteratedDeriv_support (m : ℕ) :
    support (iteratedDeriv (m + 1) profile) ⊆
      {v : ℝ | 1 / 5 ≤ |v - 1 / 2| ∧ |v - 1 / 2| ≤ 1 / 3} := by
  intro v hv
  change iteratedDeriv (m + 1) profile v ≠ 0 at hv
  constructor
  · by_contra h
    apply hv
    rw [(profile_eventually_one (lt_of_not_ge h)).iteratedDeriv_eq (m + 1),
      SmoothCutoffs.iteratedDeriv_const_succ]
  · by_contra h
    apply hv
    rw [(profile_eventually_zero (lt_of_not_ge h)).iteratedDeriv_eq (m + 1),
      SmoothCutoffs.iteratedDeriv_const_succ]

/--
@isnad1 id=hascompa.0h1v.s4.49adbfc63b50 from=translated src=- shape=d6a36d95 vocab=850482a5
-/
theorem profile_iteratedDeriv_compact (m : ℕ) :
    HasCompactSupport (iteratedDeriv m profile) := by
  induction m with
  | zero => exact profileBump.hasCompactSupport
  | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv

/--
@isnad1 id=ex.0h1v.s7.05d82631e175 from=translated src=- shape=a44aa841 vocab=5e0dea50
-/
theorem profile_jet_bounded (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, ‖iteratedFDeriv ℝ m profile v‖ ≤ C := by
  obtain ⟨C, hC⟩ := (profile_iteratedDeriv_compact m).exists_bound_of_continuous
    (profile_contDiff.continuous_iteratedDeriv m (nat_le_infty m))
  refine ⟨max C 0, le_max_right _ _, fun v => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (hC v).trans (le_max_left _ _)

noncomputable def slotCutoff (L : ℝ) (v : ℝ) : ℝ := profile (v / L)

/--
@isnad1 id=contdiff.0h1v.s5.9b02f8b21c7c from=translated src=- shape=0fc4d29f vocab=2f665406
-/
theorem slotCutoff_contDiff (L : ℝ) : ContDiff ℝ ∞ (slotCutoff L) :=
  profile_contDiff.comp (contDiff_id.div_const L)

/--
@isnad1 id=eq.0h2v.s6.f059f8d1372d from=translated src=- shape=83436dfb vocab=a56e4a28
-/
theorem slotCutoff_deriv (L v : ℝ) :
    deriv (slotCutoff L) v = L⁻¹ * deriv profile (v / L) := by
  have hp := (profile_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
    (x := v / L)
  have hh := hp.comp v ((hasDerivAt_id v).div_const L)
  unfold slotCutoff
  simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using hh.deriv

/--
@isnad1 id=eq.1h2v.s6.0d0b222112a7 from=translated src=- shape=38c04315 vocab=f30b2c2a
-/
theorem slot_normalized_distance {L : ℝ} (hL : 0 < L) (v : ℝ) :
    |v / L - 1 / 2| = |v - L / 2| / L := by
  have he : v / L - 1 / 2 = (v - L / 2) / L := by
    apply (eq_div_iff hL.ne').2
    rw [sub_mul, div_mul_cancel₀ _ hL.ne']
    ring
  rw [he, abs_div, abs_of_pos hL]

/--
@isnad1 id=eq.2h2v.s6.0df1941de8cd from=translated src=- shape=e16b30da vocab=c6f93fad
-/
theorem slotCutoff_one {L v : ℝ} (hL : 0 < L) (hv : |v - L / 2| ≤ L / 5) :
    slotCutoff L v = 1 := by
  apply profile_one
  rw [slot_normalized_distance hL]
  apply (div_le_iff₀ hL).2
  linarith

/--
@isnad1 id=eq.2h2v.s6.9c6b92946e44 from=translated src=- shape=0cfd18cf vocab=c6f93fad
-/
theorem slotCutoff_zero {L v : ℝ} (hL : 0 < L) (hv : L / 3 ≤ |v - L / 2|) :
    slotCutoff L v = 0 := by
  apply profile_zero
  rw [slot_normalized_distance hL]
  apply (le_div_iff₀ hL).2
  linarith

/-- The derivative error is supported strictly inside the slot and outside
the central plateau; in particular it lies near the entry or exit.
@isnad1 id=and.2h2v.s7.f8598d506853 from=translated src=- shape=fa077434 vocab=7c1b2ab5
-/
theorem slotCutoff_deriv_support {L v : ℝ} (hL : 0 < L)
    (hv : deriv (slotCutoff L) v ≠ 0) :
    L / 5 ≤ |v - L / 2| ∧ |v - L / 2| ≤ L / 3 := by
  have hd : deriv profile (v / L) ≠ 0 := by
    intro hz
    exact hv (by rw [slotCutoff_deriv, hz, mul_zero])
  have hh := profile_iteratedDeriv_support 0 (by simpa using hd)
  change 1 / 5 ≤ |v / L - 1 / 2| ∧ |v / L - 1 / 2| ≤ 1 / 3 at hh
  rw [slot_normalized_distance hL] at hh
  constructor
  · have ht := (le_div_iff₀ hL).1 hh.1
    linarith
  · have ht := (div_le_iff₀ hL).1 hh.2
    linarith

/-- The precise Gaussian tail bound uses the full plateau radius.
@isnad1 id=le.3h3v.s7.6ab20db4c4dd from=translated src=- shape=2590c94e vocab=19fe2712
-/
theorem gaussian_off_plateau {c L v : ℝ} (hc : 0 ≤ c) (hL : 0 < L)
    (hv : L / 5 ≤ |v - L / 2|) :
    Real.exp (-c * (v - L / 2) ^ 2 / L) ≤ Real.exp (-(c / 25) * L) := by
  have hsq : (L / 5) ^ 2 ≤ (v - L / 2) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (by positivity : 0 ≤ L / 5) hv 2
  apply Real.exp_le_exp.2
  apply (div_le_iff₀ hL).2
  nlinarith [mul_le_mul_of_nonneg_left hsq hc]

/-- The square root of the actual flat edge is another member of that family.
@isnad1 id=eq.0h2v.s4.582411a9c9c5 from=translated src=- shape=523b9e3d vocab=edb341ed
-/
theorem sqrt_edge (c x : ℝ) : Real.sqrt (FlatCutoff.edge c x) = FlatCutoff.edge (c / 2) x := by
  by_cases hx : x ≤ 0
  · simp [FlatCutoff.edge_of_nonpos _ hx]
  · rw [FlatCutoff.edge_of_pos _ (lt_of_not_ge hx),
      FlatCutoff.edge_of_pos _ (lt_of_not_ge hx)]
    rw [← Real.exp_half]
    congr 1
    ring

/--
@isnad1 id=eq.0h4v.s5.e6d5b609fdbc from=translated src=- shape=d0f72bdd vocab=8dde7033
-/
theorem sqrt_zeta (cL cR R x : ℝ) :
    Real.sqrt (WeightedRadialPrimitive.zeta cL cR R x) =
      WeightedRadialPrimitive.zeta (cL / 2) (cR / 2) R x := by
  rw [WeightedRadialPrimitive.zeta, Real.sqrt_mul (FlatCutoff.edge_nonneg _ _),
    sqrt_edge, sqrt_edge]
  rfl

/-- A single constant covers the entire slow shell, including approach to
either edge.  This is derived from the constructed `FlatCutoff.edge`.
@isnad1 id=ex.2h4v.s6.d0a245b2b175 from=translated src=- shape=d3fd8908 vocab=e731da31
-/
theorem sqrt_zeta_inverse_power_bounded {cL cR : ℝ} (hcL : 0 < cL) (hcR : 0 < cR)
    (R : ℝ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ioo (0 : ℝ) R,
      Real.sqrt (WeightedRadialPrimitive.zeta cL cR R x) *
        (max 1 (WeightedRadialPrimitive.delta R x)⁻¹) ^ k ≤ C := by
  obtain ⟨C, hC, hb⟩ := WeightedRadialPrimitive.weight_uniform_bound
    (cL := cL / 2) (cR := cR / 2)
    (div_pos hcL (by norm_num)) (div_pos hcR (by norm_num)) R k
  refine ⟨C, hC, fun x hx => ?_⟩
  have hd := WeightedRadialPrimitive.delta_pos hx
  have hm : (1 : ℝ) ≤ (WeightedRadialPrimitive.delta R x)⁻¹ :=
    (one_le_inv₀ hd).2 (WeightedRadialPrimitive.delta_le_one R x)
  rw [max_eq_right hm, sqrt_zeta]
  simpa only [WeightedRadialPrimitive.weight, div_eq_mul_inv, inv_pow] using hb x hx

/-! ## Exponential decay along the actual bands -/

/-- An elementary global bound, including the finite initial part of a sequence.
@isnad1 id=le.2h3v.s6.d7b476e78e5b from=translated src=- shape=e633e05a vocab=135158ca
-/
theorem polynomial_exp_bound {c : ℝ} (hc : 0 < c) (p : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ p * Real.exp (-c * x) ≤
      ((p.factorial : ℝ) / c ^ p) * Real.exp c := by
  have hfac : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  have hb := (div_le_iff₀ hfac).1
    (Real.pow_div_factorial_le_exp (c * (1 + x))
      (mul_nonneg hc.le (by linarith : 0 ≤ 1 + x)) p)
  have hp : 0 < c ^ p := pow_pos hc p
  calc
    _ = ((c * (1 + x)) ^ p / c ^ p) * Real.exp (-c * x) := by
      rw [mul_pow, mul_div_cancel_left₀ _ (ne_of_gt hp)]
    _ ≤ ((Real.exp (c * (1 + x)) * p.factorial) / c ^ p) * Real.exp (-c * x) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb hp.le) (Real.exp_pos _).le
    _ = ((p.factorial : ℝ) / c ^ p) *
        (Real.exp (c * (1 + x)) * Real.exp (-c * x)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/--
@isnad1 id=eq.0h2v.s5.11b0077c4d0c from=translated src=- shape=a7b64c4e vocab=ba57a172
-/
theorem Q_rpow_eq_exp (N : ℝ) (n : ℕ) :
    ChartScales.Q n ^ N = Real.exp (-(N * Real.log 2) * (n : ℝ)) := by
  unfold ChartScales.Q SlotColoring.dyadicQ
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- Every polynomial in `S=n²` times a Gaussian tail is bounded by every
real power of the actual dyadic `Q=2⁻ⁿ`. No asymptotic surrogate is used.
@isnad1 id=ex.1h3v.s6.771dc01c3e38 from=translated src=- shape=602bf00a vocab=7ea066fb
-/
theorem gaussian_beats_Q_power {c : ℝ} (hc : 0 < c) (p : ℕ) (N : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (1 + ChartScales.S n) ^ p * Real.exp (-c * ChartScales.S n) ≤
        C * ChartScales.Q n ^ N := by
  let A : ℝ := N * Real.log 2
  let K : ℝ := A ^ 2 / (2 * c)
  let B : ℝ := ((p.factorial : ℝ) / (c / 2) ^ p) * Real.exp (c / 2)
  refine ⟨B * Real.exp K, by dsimp [B]; positivity, ?_⟩
  intro n
  have hlin : A * (n : ℝ) ≤ c / 2 * (n : ℝ) ^ 2 + K := by
    have hs := sq_nonneg (c * (n : ℝ) - A)
    have hc2 : 0 < 2 * c := by positivity
    suffices A * (n : ℝ) - c / 2 * (n : ℝ) ^ 2 ≤ K by linarith
    dsimp [K]
    apply (le_div_iff₀ hc2).2
    nlinarith
  have hexp : Real.exp (-c * ChartScales.S n) ≤
      Real.exp (-(c / 2) * ChartScales.S n) * Real.exp K * ChartScales.Q n ^ N := by
    rw [Q_rpow_eq_exp, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    dsimp [ChartScales.S, A] at *
    linarith
  calc
    _ ≤ (1 + ChartScales.S n) ^ p *
        (Real.exp (-(c / 2) * ChartScales.S n) * Real.exp K * ChartScales.Q n ^ N) :=
      mul_le_mul_of_nonneg_left hexp (by unfold ChartScales.S; positivity)
    _ = ((1 + ChartScales.S n) ^ p * Real.exp (-(c / 2) * ChartScales.S n)) *
        Real.exp K * ChartScales.Q n ^ N := by ring
    _ ≤ B * Real.exp K * ChartScales.Q n ^ N := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _).le
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact polynomial_exp_bound (by linarith : 0 < c / 2) p (sq_nonneg (n : ℝ))
    _ = _ := by ring

/--
@isnad1 id=le.2h4v.s6.0fc08ea95de2 from=translated src=- shape=cf5d1c1c vocab=dac704fb
-/
theorem gaussian_length_comparison {c κ L S : ℝ} (hc : 0 ≤ c) (hL : κ * S ≤ L) :
    Real.exp (-(c / 25) * L) ≤ Real.exp (-(c * κ / 25) * S) := by
  apply Real.exp_le_exp.2
  nlinarith [mul_le_mul_of_nonneg_left hL hc]

/-- A fixed power loss consumes only half of a Gaussian tail.
@isnad1 id=ex.1h2v.s6.e22878c9b86d from=translated src=- shape=2feaec0b vocab=7cce8834
-/
theorem fixed_power_gaussian_bound {c : ℝ} (hc : 0 < c) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ChartScales.Q n ^ r * Real.exp (-c * ChartScales.S n) ≤
        C * Real.exp (-(c / 2) * ChartScales.S n) := by
  obtain ⟨C, hC, hb⟩ := gaussian_beats_Q_power (by linarith : 0 < c / 2) 0 (-r)
  refine ⟨C, hC, fun n => ?_⟩
  have he : Real.exp (-c * ChartScales.S n) =
      Real.exp (-(c / 2) * ChartScales.S n) * Real.exp (-(c / 2) * ChartScales.S n) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hb' : Real.exp (-(c / 2) * ChartScales.S n) ≤ C * ChartScales.Q n ^ (-r) := by
    simpa only [pow_zero, one_mul] using hb n
  have hQ := ChartScales.Q_pos n
  calc
    _ = (ChartScales.Q n ^ r * Real.exp (-(c / 2) * ChartScales.S n)) *
        Real.exp (-(c / 2) * ChartScales.S n) := by rw [he]; ring
    _ ≤ (ChartScales.Q n ^ r * (C * ChartScales.Q n ^ (-r))) *
        Real.exp (-(c / 2) * ChartScales.S n) := by gcongr
    _ = _ := by
      rw [show ChartScales.Q n ^ r * (C * ChartScales.Q n ^ (-r)) =
        C * (ChartScales.Q n ^ r * ChartScales.Q n ^ (-r)) by ring,
        ← Real.rpow_add hQ, add_neg_cancel, Real.rpow_zero, mul_one]

/-! ## The actual cutoff products and all their stripped derivatives -/

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/--
@isnad1 id=ex.1h2v.s8.c527ccea722c from=translated src=- shape=7fbc9b3a vocab=23f102be
-/
theorem finite_jet_bounds {g : ℝ → ℝ}
    (hb : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ C)
    (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ C := by
  classical
  choose C hC hb using hb
  refine ⟨∑ j ∈ Finset.range (m + 1), C j, Finset.sum_nonneg (fun j _ => hC j), ?_⟩
  intro j hj x
  exact (hb j x).trans (Finset.single_le_sum (fun i _ => hC i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

/--
@isnad1 id=contdiff.0h0v.s5.07c20d8f3f95 from=translated src=- shape=cf5b4983 vocab=ec335728
-/
theorem profileDeriv_contDiff : ContDiff ℝ ∞ (deriv profile) :=
  (contDiff_infty_iff_deriv.mp profile_contDiff).2

/--
@isnad1 id=ex.0h1v.s7.53668ecb26f5 from=translated src=- shape=ea3c50b3 vocab=42758450
-/
theorem profileDeriv_jet_bounded (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ m (deriv profile) x‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := profile_jet_bounded (m + 1)
  refine ⟨C, hC, fun x => ?_⟩
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ'] using hb x

/--
@isnad1 id=contdiff.0h0v.s5.5de79cd37b2e from=translated src=- shape=09ff254a vocab=aa009996
-/
theorem omittedProfile_contDiff : ContDiff ℝ ∞ (fun x => 1 - profile x) :=
  contDiff_const.sub profile_contDiff

/--
@isnad1 id=ex.0h1v.s7.0d0238a39779 from=translated src=- shape=12305284 vocab=9bdf7ece
-/
theorem omittedProfile_jet_bounded (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ m (fun y => 1 - profile y) x‖ ≤ C := by
  cases m with
  | zero =>
    refine ⟨1, zero_le_one, fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (by
      linarith [(profile_mem_Icc x).2] : 0 ≤ 1 - profile x)]
    linarith [(profile_mem_Icc x).1]
  | succ m =>
    obtain ⟨C, hC, hb⟩ := profile_jet_bounded (m + 1)
    refine ⟨C, hC, fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_const_sub (Nat.succ_pos m) (1 : ℝ)]
    change ‖iteratedDeriv (m + 1) (fun y => -profile y) x‖ ≤ C
    rw [iteratedDeriv_fun_neg, norm_neg]
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hb x

/--
@isnad1 id=le.1h6v.s9.82bc1994f141 from=translated src=- shape=9cd9ec64 vocab=b0d52750
-/
theorem norm_affine_comp_jet_le {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (A : D →L[ℝ] ℝ) (b : ℝ) (x : D) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => g (b + A y)) x‖ ≤
      ‖iteratedFDeriv ℝ j g (b + A x)‖ * ‖A‖ ^ j := by
  have hh : ContDiff ℝ ∞ (fun z => g (b + z)) :=
    hg.comp (contDiff_const.add contDiff_id)
  have hd := A.iteratedFDeriv_comp_right hh x (i := j) (nat_le_infty j)
  change ‖iteratedFDeriv ℝ j ((fun z => g (b + z)) ∘ A) x‖ ≤ _
  rw [hd]
  simpa only [iteratedFDeriv_comp_add_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] using
    (iteratedFDeriv ℝ j (fun z => g (b + z)) (A x)).norm_compContinuousLinearMap_le
      (fun _ : Fin j => A)

open WeightedClasses

/-- The offset never enters the bound. Thus translated copies have the same
constants, even when their centers differ by arbitrarily many periods.
@isnad1 id=unweight.3h5v.s9.745dcf3c0ee0 from=translated src=- shape=9d24f9cd vocab=515ed26d
-/
theorem affine_profile_memClass (s : StripData D) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g)
    (hb : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ C)
    (A : ℕ → D →L[ℝ] ℝ) (b : ℕ → ℝ)
    (hA : ∃ K : ℝ, 1 ≤ K ∧ ∃ p : ℕ, ∀ n, ‖A n‖ ≤ K * s.slow n ^ p) :
    UnweightedClass s 0 (fun n x => g (b n + A n x)) := by
  obtain ⟨K, hK, p, hA⟩ := hA
  refine ⟨fun _ _ _ => zero_le_one,
    fun n => (hg.comp (contDiff_const.add (A n).contDiff)).contDiffOn, ?_⟩
  intro m
  obtain ⟨C, hC, hb⟩ := finite_jet_bounds hb m
  refine ⟨C * K ^ m, by positivity, p * m, ?_⟩
  intro n x hx j hj
  have hgrowth := s.one_le_growth n x
  have hbase : 1 ≤ K * s.growth n x ^ p :=
    one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hgrowth)
  have hAn : ‖A n‖ ≤ K * s.growth n x ^ p :=
    (hA n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (s.one_le_slow n)) (s.slow_le_growth n x) p)
      (zero_le_one.trans hK))
  calc
    _ ≤ ‖iteratedFDeriv ℝ j g (b n + A n x)‖ * ‖A n‖ ^ j :=
      norm_affine_comp_jet_le hg (A n) (b n) x j
    _ ≤ C * (K * s.growth n x ^ p) ^ m :=
      mul_le_mul (hb j hj _) ((pow_le_pow_left₀ (norm_nonneg _) hAn j).trans
        (pow_le_pow_right₀ hbase hj)) (pow_nonneg (norm_nonneg _) _) hC
    _ = majorant s (fun _ _ => 1) 0 (C * K ^ m) (p * m) n x := by
      simp only [majorant, Real.rpow_zero, mul_one, mul_pow, ← pow_mul]
      ring

/-- The two excluded errors, retained as actual functions. `θ` is the
normalized slot coordinate `v/L`.-/
noncomputable def cutoffError (L : ℝ) (θ : D → ℝ) (u f : D → E) (x : D) : E :=
  (L⁻¹ * deriv profile (θ x)) • u x + (1 - profile (θ x)) • f x

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/--
@isnad1 id=eq.0h7v.s8.0d914acfb386 from=translated src=- shape=9bd592f5 vocab=650ccc50
-/
theorem cutoffError_eq_slot (L : ℝ) (v : D → ℝ) (u f : D → E) (x : D) :
    cutoffError L (fun y => v y / L) u f x =
      deriv (slotCutoff L) (v x) • u x + (1 - slotCutoff L (v x)) • f x := by
  rw [slotCutoff_deriv]
  rfl

/--
@isnad1 id=contdiff.3h7v.s7.91c78efb7765 from=translated src=- shape=301f6897 vocab=47c93862
-/
theorem cutoffError_contDiffOn {U : Set D} (L : ℝ) {θ : D → ℝ} {u f : D → E}
    (hθ : ContDiffOn ℝ ∞ θ U) (hu : ContDiffOn ℝ ∞ u U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (cutoffError L θ u f) U := by
  exact ((contDiffOn_const.mul (profileDeriv_contDiff.comp_contDiffOn hθ)).smul hu).add
    ((contDiffOn_const.sub (profile_contDiff.comp_contDiffOn hθ)).smul hf)

omit [NormedSpace ℝ D] in
/--
@isnad1 id=eventual.2h7v.s7.f27a04bb983c from=translated src=- shape=a1540111 vocab=24cc02fb
-/
theorem cutoffError_eventually_zero (L : ℝ) {θ : D → ℝ} (u f : D → E) {x : D}
    (hθ : ContinuousAt θ x) (hx : |θ x - 1 / 2| < 1 / 5) :
    cutoffError L θ u f =ᶠ[𝓝 x] fun _ => 0 := by
  have hprofile := (profile_eventually_one hx).comp_tendsto hθ
  have hderiv := (profile_eventually_one hx).deriv.comp_tendsto hθ
  filter_upwards [hprofile, hderiv] with y hy hdy
  have hy' : profile (θ y) = 1 := by simpa using hy
  have hdy' : deriv profile (θ y) = 0 := by simpa using hdy
  simp [cutoffError, hy', hdy']

/--
@isnad1 id=eq.2h8v.s8.d832ef1886ea from=translated src=- shape=b2ffc49e vocab=0da3c961
-/
theorem cutoffError_jet_zero_on_plateau (L : ℝ) {θ : D → ℝ} (u f : D → E) {x : D}
    (hθ : ContinuousAt θ x) (hx : |θ x - 1 / 2| < 1 / 5) (j : ℕ) :
    iteratedFDeriv ℝ j (cutoffError L θ u f) x = 0 := by
  have he := cutoffError_eventually_zero L u f hθ hx
  have he' : cutoffError L θ u f =ᶠ[𝓝[univ] x] fun _ => 0 := by
    simpa only [nhdsWithin_univ] using he
  simpa only [iteratedFDerivWithin_univ, iteratedFDeriv_fun_zero, Pi.zero_apply] using
    he'.iteratedFDerivWithin_eq (𝕜 := ℝ) he.self_of_nhds j

/-- This class bound is derived by all-order Leibniz, from the actual wave
and source classes and the constructed cutoff profile.
@isnad1 id=waveclas.4h10v.s8.ea1b492ee77b from=translated src=- shape=e7fb62ba vocab=9c948a4d
-/
theorem cutoffError_mem_wave {s : StripData D} {P : ℕ → D → ℝ} {α : ℝ}
    {u f : ℕ → D → E} (hu : WaveClass s P α u) (hf : WaveClass s P α f)
    (L : ℕ → ℝ) (A : ℕ → D →L[ℝ] ℝ) (b : ℕ → ℝ)
    (hA : ∃ K : ℝ, 1 ≤ K ∧ ∃ p : ℕ, ∀ n, ‖A n‖ ≤ K * s.slow n ^ p)
    (hL : BandBound s 0 (fun n => (L n)⁻¹)) :
    WaveClass s P α (fun n => cutoffError (L n) (fun x => b n + A n x) (u n) (f n)) := by
  have hd := (affine_profile_memClass s profileDeriv_contDiff profileDeriv_jet_bounded A b hA).band_smul hL
  have ho := affine_profile_memClass s omittedProfile_contDiff omittedProfile_jet_bounded A b hA
  have hdu := hd.smul hu
  have hof := ho.smul hf
  have hdu' : WaveClass s P α
      (fun n x => ((L n)⁻¹ * deriv profile (b n + A n x)) • u n x) := by
    simpa only [UnweightedClass, WaveClass, zero_add, add_zero, one_mul, smul_eq_mul] using hdu
  have hof' : WaveClass s P α
      (fun n x => (1 - profile (b n + A n x)) • f n x) := by
    simpa only [UnweightedClass, WaveClass, zero_add, one_mul] using hof
  exact hdu'.add hof'

/-- A slow weight controlled by the actual two-sided exponential-flat edge.
The comparison permits additional cutoffs of size at most one.-/
structure FlatEdges (s : StripData D) where
  leftDecay : ℝ
  rightDecay : ℝ
  left_pos : 0 < leftDecay
  right_pos : 0 < rightDecay
  width : ℝ
  position : D → ℝ
  position_mem : ∀ x ∈ s.domain, position x ∈ Ioo 0 width
  delta_eq : ∀ x ∈ s.domain, s.delta x = WeightedRadialPrimitive.delta width (position x)
  zeta_le : ∀ x ∈ s.domain,
    s.zeta x ≤ WeightedRadialPrimitive.zeta leftDecay rightDecay width (position x)

/--
@isnad1 id=ex.0h4v.s6.c5f18243b3bf from=translated src=- shape=c8001c66 vocab=7065e3f9
-/
theorem FlatEdges.uniform_weight {s : StripData D} (e : FlatEdges s) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ s.domain,
      Real.sqrt (s.zeta x) * (max 1 (s.delta x)⁻¹) ^ k ≤ C := by
  obtain ⟨C, hC, hb⟩ := sqrt_zeta_inverse_power_bounded e.left_pos e.right_pos e.width k
  refine ⟨C, hC, fun x hx => ?_⟩
  rw [e.delta_eq x hx]
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (e.zeta_le x hx))
    (pow_nonneg (zero_le_one.trans (le_max_left _ _)) k)).trans
      (hb (e.position x) (e.position_mem x hx))

/-- Only the actual scale identity and a polynomial slow-scale upper bound
are used. The exponent may be any real number.-/
structure BandScaleControl (s : StripData D) where
  power : ℝ
  epsilon_eq : ∀ n, s.epsilon n = ChartScales.Q n ^ power
  constant : ℝ
  constant_one_le : 1 ≤ constant
  degree : ℕ
  slow_le : ∀ n, s.slow n ≤ constant * (1 + ChartScales.S n) ^ degree

/-- Native slot data before restriction to the physical graph.  The cutoff
coordinate is affine, and no spatial derivatives of a band index occur.-/
structure SlotFamily (s : StripData D) where
  length : ℕ → ℝ
  length_pos : ∀ n, 0 < length n
  linear : ℕ → D →L[ℝ] ℝ
  offset : ℕ → ℝ
  linear_bound : ∃ K : ℝ, 1 ≤ K ∧ ∃ p : ℕ, ∀ n, ‖linear n‖ ≤ K * s.slow n ^ p
  inverse_length_bound : BandBound s 0 (fun n => (length n)⁻¹)
  length_scale : ℝ
  length_scale_pos : 0 < length_scale
  length_lower : ∀ n, length_scale * ChartScales.S n ≤ length n

namespace SlotFamily

noncomputable def coordinate {s : StripData D} (g : SlotFamily s) (n : ℕ) (x : D) : ℝ :=
  g.offset n + g.linear n x

noncomputable def cutoff {s : StripData D} (g : SlotFamily s) (n : ℕ) (x : D) : ℝ :=
  profile (g.coordinate n x)

noncomputable def error {s : StripData D} (g : SlotFamily s) (u f : ℕ → D → E)
    (n : ℕ) : D → E := cutoffError (g.length n) (g.coordinate n) (u n) (f n)

/--
@isnad1 id=contdiff.0h4v.s5.a205329f18cc from=translated src=- shape=90a76835 vocab=a8efca63
-/
theorem coordinate_contDiff {s : StripData D} (g : SlotFamily s) (n : ℕ) :
    ContDiff ℝ ∞ (g.coordinate n) := contDiff_const.add (g.linear n).contDiff

/--
@isnad1 id=unweight.0h3v.s5.9f317a83f018 from=translated src=- shape=9c2ec036 vocab=82c3b708
-/
theorem cutoff_memClass {s : StripData D} (g : SlotFamily s) :
    UnweightedClass s 0 g.cutoff :=
  affine_profile_memClass s profile_contDiff profile_jet_bounded g.linear g.offset g.linear_bound

/--
@isnad1 id=waveclas.2h8v.s6.53f289d0e03f from=translated src=- shape=4c7612b3 vocab=0c3ba943
-/
theorem error_mem_wave {s : StripData D} (g : SlotFamily s) {P : ℕ → D → ℝ}
    {α : ℝ} {u f : ℕ → D → E} (hu : WaveClass s P α u) (hf : WaveClass s P α f) :
    WaveClass s P α (g.error u f) :=
  cutoffError_mem_wave hu hf g.length g.linear g.offset g.linear_bound g.inverse_length_bound

/-- The derivative in a direction with `D(v)=1` is the exact coefficient
used in the retained cutoff error, because `v=L θ`.
@isnad1 id=eq.1h6v.s8.97eea141b613 from=translated src=- shape=79e512d4 vocab=5016c3d2
-/
theorem cutoff_directional {s : StripData D} (g : SlotFamily s) (n : ℕ) (x w : D)
    (hw : g.linear n w = (g.length n)⁻¹) :
    fderiv ℝ (g.cutoff n) x w =
      (g.length n)⁻¹ * deriv profile (g.coordinate n x) := by
  have hp := (profile_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
    (x := g.coordinate n x)
  have hθ : HasFDerivAt (g.coordinate n) (g.linear n) x :=
    (g.linear n).hasFDerivAt.const_add (g.offset n)
  have hd := hp.hasFDerivAt.comp x hθ
  have he := congrArg (fun A : D →L[ℝ] ℝ => A w) hd.fderiv
  unfold cutoff
  simpa [hw, mul_comm, Function.comp_def] using he

/--
@isnad1 id=eq.1h9v.s9.801ebce98612 from=translated src=- shape=c3762dec vocab=0686a34e
-/
theorem error_eq_directional {s : StripData D} (g : SlotFamily s) (u f : ℕ → D → E)
    (n : ℕ) (x w : D) (hw : g.linear n w = (g.length n)⁻¹) :
    g.error u f n x =
      fderiv ℝ (g.cutoff n) x w • u n x + (1 - g.cutoff n x) • f n x := by
  rw [g.cutoff_directional n x w hw]
  rfl

/-- Uniform polynomial-times-Gaussian bound for the two exact cutoff products.
The only field estimates assumed are the original wave/source classes and
the Gaussian upper bound for their common envelope.
@isnad1 id=ex.4h12v.s8.3799b7b40325 from=translated src=- shape=6cb18c97 vocab=d80b2d13
-/
theorem error_gaussian_bound {s : StripData D} (g : SlotFamily s)
    (edges : FlatEdges s) (scales : BandScaleControl s)
    {P : ℕ → D → ℝ} {α c : ℝ} {u f : ℕ → D → E}
    (hu : WaveClass s P α u) (hf : WaveClass s P α f) (hc : 0 < c)
    (hP : ∀ n x, x ∈ s.domain →
      P n x ≤ Real.exp (-c * (g.coordinate n x - 1 / 2) ^ 2 * g.length n))
    (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ n x, x ∈ s.domain → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (g.error u f n) x‖ ≤
        C * (1 + ChartScales.S n) ^ d *
          Real.exp (-(c * g.length_scale / 50) * ChartScales.S n) := by
  obtain ⟨A, hA, p, hb⟩ := (g.error_mem_wave hu hf).bounds m
  obtain ⟨B, hB, hweight⟩ := edges.uniform_weight p
  have hscale := g.length_scale_pos
  have hconstant := scales.constant_one_le
  have hdec : 0 < c * g.length_scale / 25 := by positivity
  obtain ⟨C, hC, hgauss⟩ := fixed_power_gaussian_bound hdec (scales.power * α)
  refine ⟨A * B * scales.constant ^ p * C, by positivity, scales.degree * p, ?_⟩
  intro n x hx j hj
  have hQ := ChartScales.Q_pos n
  by_cases hmid : |g.coordinate n x - 1 / 2| < 1 / 5
  · have hz := cutoffError_jet_zero_on_plateau (g.length n) (u n) (f n)
      (g.coordinate_contDiff n).continuous.continuousAt hmid j
    change iteratedFDeriv ℝ j (g.error u f n) x = 0 at hz
    rw [hz, norm_zero]
    have hS : 0 ≤ ChartScales.S n := sq_nonneg _
    positivity
  have htail : 1 / 5 ≤ |g.coordinate n x - 1 / 2| := le_of_not_gt hmid
  have hsq : (1 / 25 : ℝ) ≤ (g.coordinate n x - 1 / 2) ^ 2 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 5) htail 2
    norm_num [sq_abs] at hh ⊢
    exact hh
  have hPg : P n x ≤ Real.exp (-(c * g.length_scale / 25) * ChartScales.S n) := by
    apply (hP n x hx).trans
    apply (Real.exp_le_exp.2 ?_).trans (gaussian_length_comparison hc.le (g.length_lower n))
    nlinarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg hc.le (g.length_pos n).le)]
  have hslow0 : 0 ≤ s.slow n := zero_le_one.trans (s.one_le_slow n)
  have hK0 : 0 ≤ scales.constant := zero_le_one.trans scales.constant_one_le
  have hslowp : s.slow n ^ p ≤
      scales.constant ^ p * (1 + ChartScales.S n) ^ (scales.degree * p) := by
    simpa only [mul_pow, ← pow_mul] using pow_le_pow_left₀ hslow0 (scales.slow_le n) p
  have hmajor : majorant s (fun n x => Real.sqrt (s.zeta x) * P n x) α A p n x ≤
      (A * B * scales.constant ^ p) * ChartScales.Q n ^ (scales.power * α) *
        ((1 + ChartScales.S n) ^ (scales.degree * p) *
          Real.exp (-(c * g.length_scale / 25) * ChartScales.S n)) := by
    rw [majorant, StripData.growth, mul_pow, scales.epsilon_eq,
      ← Real.rpow_mul hQ.le]
    calc
      _ = (A * ChartScales.Q n ^ (scales.power * α) * s.slow n ^ p) *
          (Real.sqrt (s.zeta x) * max 1 (s.delta x)⁻¹ ^ p) * P n x := by ring
      _ ≤ (A * ChartScales.Q n ^ (scales.power * α) * s.slow n ^ p) *
          (Real.sqrt (s.zeta x) * max 1 (s.delta x)⁻¹ ^ p) *
            Real.exp (-(c * g.length_scale / 25) * ChartScales.S n) :=
        mul_le_mul_of_nonneg_left hPg (by positivity)
      _ ≤ (A * ChartScales.Q n ^ (scales.power * α) * s.slow n ^ p) * B *
            Real.exp (-(c * g.length_scale / 25) * ChartScales.S n) := by
        gcongr
        exact hweight x hx
      _ ≤ (A * ChartScales.Q n ^ (scales.power * α) *
          (scales.constant ^ p * (1 + ChartScales.S n) ^ (scales.degree * p))) * B *
            Real.exp (-(c * g.length_scale / 25) * ChartScales.S n) := by
        gcongr
      _ = _ := by ring
  calc
    _ ≤ majorant s (fun n x => Real.sqrt (s.zeta x) * P n x) α A p n x := hb n x hx j hj
    _ ≤ _ := hmajor
    _ = (A * B * scales.constant ^ p) * (1 + ChartScales.S n) ^ (scales.degree * p) *
        (ChartScales.Q n ^ (scales.power * α) *
          Real.exp (-(c * g.length_scale / 25) * ChartScales.S n)) := by ring
    _ ≤ (A * B * scales.constant ^ p) * (1 + ChartScales.S n) ^ (scales.degree * p) *
        (C * Real.exp (-((c * g.length_scale / 25) / 2) * ChartScales.S n)) := by
      have hS : 0 ≤ ChartScales.S n := sq_nonneg _
      exact mul_le_mul_of_nonneg_left (hgauss n) (by positivity)
    _ = _ := by
      rw [show c * g.length_scale / 25 / 2 = c * g.length_scale / 50 by ring]
      ring

/-- Every prescribed dyadic power is gained, for all actual stripped jets.
@isnad1 id=ex.4h13v.s8.c02e9b4f9a29 from=translated src=- shape=8272a207 vocab=211edfd8
-/
theorem error_stripped_bound {s : StripData D} (g : SlotFamily s)
    (edges : FlatEdges s) (scales : BandScaleControl s)
    {P : ℕ → D → ℝ} {α c : ℝ} {u f : ℕ → D → E}
    (hu : WaveClass s P α u) (hf : WaveClass s P α f) (hc : 0 < c)
    (hP : ∀ n x, x ∈ s.domain →
      P n x ≤ Real.exp (-c * (g.coordinate n x - 1 / 2) ^ 2 * g.length n))
    (m : ℕ) (N : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, x ∈ s.domain → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (g.error u f n) x‖ ≤ C * ChartScales.Q n ^ N := by
  obtain ⟨A, hA, d, ha⟩ := g.error_gaussian_bound edges scales hu hf hc hP m
  have hscale := g.length_scale_pos
  obtain ⟨B, hB, hb⟩ := gaussian_beats_Q_power (by positivity : 0 < c * g.length_scale / 50) d N
  refine ⟨A * B, by positivity, fun n x hx j hj => ?_⟩
  calc
    _ ≤ A * (1 + ChartScales.S n) ^ d *
        Real.exp (-(c * g.length_scale / 50) * ChartScales.S n) := ha n x hx j hj
    _ = A * ((1 + ChartScales.S n) ^ d *
        Real.exp (-(c * g.length_scale / 50) * ChartScales.S n)) := by ring
    _ ≤ A * (B * ChartScales.Q n ^ N) := mul_le_mul_of_nonneg_left (hb n) hA
    _ = _ := by ring

/-- The excluded field belongs to every unweighted decay class. Its bound
has polynomial degree zero, so no inverse-edge factor remains hidden.
@isnad1 id=unweight.4h12v.s7.fc69ac6d6c92 from=translated src=- shape=da3146a4 vocab=7a43c3cb
-/
theorem error_all_gains {s : StripData D} (g : SlotFamily s)
    (edges : FlatEdges s) (scales : BandScaleControl s)
    {P : ℕ → D → ℝ} {α c : ℝ} {u f : ℕ → D → E}
    (hu : WaveClass s P α u) (hf : WaveClass s P α f) (hc : 0 < c)
    (hP : ∀ n x, x ∈ s.domain →
      P n x ≤ Real.exp (-c * (g.coordinate n x - 1 / 2) ^ 2 * g.length n))
    (N : ℝ) : UnweightedClass s N (g.error u f) := by
  refine ⟨fun _ _ _ => zero_le_one, (g.error_mem_wave hu hf).smooth, ?_⟩
  intro m
  obtain ⟨C, hC, hb⟩ := g.error_stripped_bound edges scales hu hf hc hP m (scales.power * N)
  refine ⟨C, hC, 0, fun n x hx j hj => ?_⟩
  simpa only [majorant, pow_zero, mul_one, scales.epsilon_eq,
    ← Real.rpow_mul (ChartScales.Q_pos n).le] using hb n x hx j hj

end SlotFamily

/-- The true native slot length is uniformly comparable from below to
`1+n²`; finitely many small bands are included by a finite minimum.
@isnad1 id=ex.2h2v.s6.93aebc8a4baf from=translated src=- shape=9745baf5 vocab=c2f6ce28
-/
theorem native_slot_length_lower (r0 h : ℝ) (hr0 : 0 < r0) (hh : 0 ≤ h) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n : ℕ,
      κ * (1 + ChartScales.S n) ≤ ChartScales.slotLength r0 h n := by
  have hL (n : ℕ) : 0 < ChartScales.slotLength r0 h n :=
    div_pos (mul_pos (by norm_num) hr0) (ChartScales.timeCoefficient_pos h n)
  have hS (n : ℕ) : 0 < 1 + ChartScales.S n := by unfold ChartScales.S; positivity
  obtain ⟨i, hi, hmin⟩ := (Finset.range 4).exists_min_image
    (fun n => ChartScales.slotLength r0 h n / (1 + ChartScales.S n))
    (by exact ⟨0, by decide⟩)
  refine ⟨min r0 (ChartScales.slotLength r0 h i / (1 + ChartScales.S i)),
    lt_min hr0 (div_pos (hL i) (hS i)), ?_⟩
  intro n
  rcases lt_or_ge n 4 with hn | hn
  · apply (le_div_iff₀ (hS n)).1
    exact (min_le_right _ _).trans (hmin n (Finset.mem_range.mpr hn))
  · have hSn : 1 ≤ ChartScales.S n := by
      have hnn : (4 : ℝ) ≤ n := by exact_mod_cast hn
      unfold ChartScales.S
      nlinarith
    calc
      _ ≤ r0 * (1 + ChartScales.S n) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (hS n).le
      _ ≤ 2 * r0 * ChartScales.S n := by nlinarith
      _ ≤ ChartScales.slotLength r0 h n := (ChartScales.slotLength_bounds r0 h hr0.le hh hn).1

/-- Actual native slots. `η` is the fixed longitudinal coordinate functional;
only the centers depend on the band. Normalizing `v` by `L` cancels `ci`.-/
noncomputable def actualSlotFamily (s : StripData D) (r0 h : ℝ)
    (hr0 : 0 < r0) (hh : 0 ≤ h) (η : D →L[ℝ] ℝ) (center : ℕ → ℝ) : SlotFamily s := by
  let κ := Classical.choose (native_slot_length_lower r0 h hr0 hh)
  have hκ := Classical.choose_spec (native_slot_length_lower r0 h hr0 hh)
  have hL (n : ℕ) : 0 < ChartScales.slotLength r0 h n :=
    div_pos (mul_pos (by norm_num) hr0) (ChartScales.timeCoefficient_pos h n)
  have hκL (n : ℕ) : κ ≤ ChartScales.slotLength r0 h n := by
    apply le_trans _ (hκ.2 n)
    have hn : 0 ≤ ChartScales.S n := sq_nonneg _
    nlinarith [hκ.1]
  refine {
    length := ChartScales.slotLength r0 h
    length_pos := hL
    linear := fun _ => (2 * r0)⁻¹ • η
    offset := fun n => (r0 - center n) / (2 * r0)
    linear_bound := ?_
    inverse_length_bound := ?_
    length_scale := κ
    length_scale_pos := hκ.1
    length_lower := ?_
  }
  · refine ⟨max 1 ‖(2 * r0)⁻¹ • η‖, le_max_left _ _, 0, fun n => ?_⟩
    simpa only [pow_zero, mul_one] using le_max_right 1 ‖(2 * r0)⁻¹ • η‖
  · refine ⟨κ⁻¹, (inv_pos.mpr hκ.1).le, 0, fun n => ?_⟩
    simp only [Real.rpow_zero, pow_zero, mul_one, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hL n))]
    simpa only [one_div] using one_div_le_one_div_of_le hκ.1 (hκL n)
  · intro n
    apply le_trans _ (hκ.2 n)
    nlinarith [hκ.1]

/--
@isnad1 id=eq.2h7v.s6.1b31d79b6b04 from=translated src=- shape=1cde90e1 vocab=138ec3b3
-/
@[simp] theorem actualSlotFamily_length (s : StripData D) (r0 h : ℝ)
    (hr0 : 0 < r0) (hh : 0 ≤ h) (η : D →L[ℝ] ℝ) (center : ℕ → ℝ) (n : ℕ) :
    (actualSlotFamily s r0 h hr0 hh η center).length n = ChartScales.slotLength r0 h n := rfl

/--
@isnad1 id=eq.2h8v.s7.815f5f7dc200 from=translated src=- shape=529f07b9 vocab=98f2a18e
-/
theorem actualSlotFamily_coordinate (s : StripData D) (r0 h : ℝ)
    (hr0 : 0 < r0) (hh : 0 ≤ h) (η : D →L[ℝ] ℝ) (center : ℕ → ℝ) (n : ℕ) (x : D) :
    (actualSlotFamily s r0 h hr0 hh η center).coordinate n x =
      (η x - center n + r0) / (2 * r0) := by
  change (r0 - center n) / (2 * r0) + ((2 * r0)⁻¹ • η) x = _
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

/--
@isnad1 id=eq.2h8v.s7.3c7e409a4a3d from=translated src=- shape=3feec469 vocab=5379fc9e
-/
theorem actualSlotFamily_cutoff (s : StripData D) (r0 h : ℝ)
    (hr0 : 0 < r0) (hh : 0 ≤ h) (η : D →L[ℝ] ℝ) (center : ℕ → ℝ) (n : ℕ) (x : D) :
    (actualSlotFamily s r0 h hr0 hh η center).cutoff n x =
      slotCutoff (ChartScales.slotLength r0 h n)
        ((η x - center n + r0) / ChartScales.timeCoefficient h n) := by
  rw [SlotFamily.cutoff, actualSlotFamily_coordinate]
  unfold slotCutoff ChartScales.slotLength
  congr 1
  field_simp [(ChartScales.timeCoefficient_pos h n).ne', hr0.ne']

/-- The reference Gaussian envelope, extended by zero away from its slot.
This is a weight, not a redefinition of either retained error.-/
noncomputable def referenceSlotEnvelope (lam u L θ : ℝ) : ℝ :=
  if θ ∈ Icc (0 : ℝ) 1 then
    GaussianEnvelope.envelope (GaussianEnvelope.referenceRate lam u L) (L / 2) (L * θ)
  else 0

/--
@isnad1 id=le.3h4v.s7.df90799f1aea from=translated src=- shape=4bbbafa5 vocab=c5a26870
-/
theorem referenceSlotEnvelope_bound {lam u L : ℝ}
    (hlam : 0 < lam) (hu : 0 < u) (hL : 0 < L) (θ : ℝ) :
    referenceSlotEnvelope lam u L θ ≤
      Real.exp (-(u * GaussianEnvelope.referenceMinSlope lam u / 2) * (θ - 1 / 2) ^ 2 * L) := by
  by_cases hθ : θ ∈ Icc (0 : ℝ) 1
  · rw [referenceSlotEnvelope, ite_eq_left hθ]
    have ht : L * θ ∈ Icc (0 : ℝ) L := ⟨mul_nonneg hL.le hθ.1, by nlinarith [hθ.2]⟩
    apply (GaussianEnvelope.reference_gaussian_bounds hlam hu hL ht).2.trans_eq
    congr 1
    field_simp [hL.ne']
  · rw [referenceSlotEnvelope, ite_eq_right hθ]
    exact (Real.exp_pos _).le

/-! ## Restriction to the actual physical graph and carrier -/

namespace SlotFamily

/--
@isnad1 id=contdiff.2h7v.s6.63b9ee1a3f41 from=translated src=- shape=dc40870c vocab=b31d5515
-/
theorem error_contDiff {s : StripData D} (g : SlotFamily s) {u f : ℕ → D → E}
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) (hf : ∀ n, ContDiff ℝ ∞ (f n)) (n : ℕ) :
    ContDiff ℝ ∞ (g.error u f n) := by
  apply contDiffOn_univ.mp
  exact cutoffError_contDiffOn (g.length n) (g.coordinate_contDiff n).contDiffOn
    (hu n).contDiffOn (hf n).contDiffOn

/-- The fundamental need only be smooth in the open slot. Away from that
slot the exact error agrees locally with the smooth source. This avoids any
smoothness assertion for a clamped ODE extension across its endpoints.
@isnad1 id=contdiff.2h7v.s7.04fa54d435b4 from=translated src=- shape=65e2b15c vocab=69babe33
-/
theorem error_contDiff_of_slot {s : StripData D} (g : SlotFamily s) {u f : ℕ → D → E}
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) {x | g.coordinate n x ∈ Ioo (0 : ℝ) 1})
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) (n : ℕ) :
    ContDiff ℝ ∞ (g.error u f n) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : g.coordinate n x ∈ Ioo (0 : ℝ) 1
  · have hU : IsOpen {y | g.coordinate n y ∈ Ioo (0 : ℝ) 1} :=
      isOpen_Ioo.preimage (g.coordinate_contDiff n).continuous
    have hus := (hu n).contDiffAt (hU.mem_nhds hx)
    have ht : ContDiffAt ℝ ∞ (g.coordinate n) x := (g.coordinate_contDiff n).contDiffAt
    exact ((contDiffAt_const.mul (profileDeriv_contDiff.contDiffAt.comp x ht)).smul hus).add
      ((contDiffAt_const.sub (profile_contDiff.contDiffAt.comp x ht)).smul (hf n).contDiffAt)
  · have hout : 1 / 3 < |g.coordinate n x - 1 / 2| := by
      have hx' : g.coordinate n x ≤ 0 ∨ 1 ≤ g.coordinate n x := by
        simpa only [mem_Ioo, not_and_or, not_lt] using hx
      rcases hx' with hx' | hx'
      · rw [abs_of_nonpos (by linarith)]
        linarith
      · rw [abs_of_nonneg (by linarith)]
        linarith
    have hp := (profile_eventually_zero hout).comp_tendsto
      (g.coordinate_contDiff n).continuous.continuousAt
    have hd := (profile_eventually_zero hout).deriv.comp_tendsto
      (g.coordinate_contDiff n).continuous.continuousAt
    have he : g.error u f n =ᶠ[𝓝 x] f n := by
      filter_upwards [hp, hd] with y hpy hdy
      have hp' : profile (g.coordinate n y) = 0 := hpy
      have hd' : deriv profile (g.coordinate n y) = 0 := by simpa using hdy
      simp [error, cutoffError, hp', hd']
    exact (hf n).contDiffAt.congr_of_eventuallyEq he

open PhysicalGraphBounds ProblemStatement

/-- Every fixed physical derivative retains arbitrarily high decay powers.
The loss is supplied by the proved physical graph theorem.
@isnad1 id=ex.9h15v.s12.d4ff6f9f7f61 from=translated src=- shape=8165c31d vocab=406daf44
-/
theorem error_physical_bound {s : StripData LiftPoint} (g : SlotFamily s)
    (edges : FlatEdges s) (scales : BandScaleControl s)
    {P : ℕ → LiftPoint → ℝ} {α c : ℝ} {u f : ℕ → LiftPoint → E}
    (hu : WaveClass s P α u) (hf : WaveClass s P α f) (hc : 0 < c)
    (hP : ∀ n x, x ∈ s.domain →
      P n x ≤ Real.exp (-c * (g.coordinate n x - 1 / 2) ^ 2 * g.length n))
    (hu_smooth : ∀ n, ContDiffOn ℝ ∞ (u n) {x | g.coordinate n x ∈ Ioo (0 : ℝ) 1})
    (hf_smooth : ∀ n, ContDiff ℝ ∞ (f n))
    {h a b : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2) (ha : 0 < a) (m : ℕ) (N : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n → ∀ p : SpaceTime,
      scaledRadial n p ∈ annulus a b → |p.1| ≤ 1 → physicalLift h n p ∈ s.domain →
      ∀ q : ℝ, 0 < q → q / 2 ≤ ChartScales.Q n → ChartScales.Q n ≤ 2 * q →
      ‖iteratedFDeriv ℝ m (g.error u f n ∘ physicalLift h n) p‖ ≤ C * q ^ N := by
  obtain ⟨A, hA, hab⟩ := g.error_stripped_bound edges scales hu hf hc hP m
    (N + (graphLoss m + 1))
  obtain ⟨C, hC, hbound⟩ := stripped_class_physical_bound (E := E) (b := b) hh hh1 ha m
    (N + (graphLoss m + 1)) 0 A hA
  refine ⟨C, hC, fun n hn p hp ht hd q hq hlo hhi => ?_⟩
  have hb := hbound n hn p hp ht q hq hlo hhi (g.error u f n)
    (g.error_contDiff_of_slot hu_smooth hf_smooth n) (fun i hi => by
      simpa only [Real.rpow_zero, mul_one] using hab n (physicalLift h n p) hd i hi)
  simpa only [add_sub_cancel_right] using hb

/-- Big-O formulation along any sequence of physical points in the controlled
annulus and slow domain.  The derivative order and power are arbitrary.
@isnad1 id=isbigo.10h16v.s12.f912ef76a9ee from=translated src=- shape=39955db0 vocab=703b0c98
-/
theorem error_physical_isBigO {s : StripData LiftPoint} (g : SlotFamily s)
    (edges : FlatEdges s) (scales : BandScaleControl s)
    {P : ℕ → LiftPoint → ℝ} {α c : ℝ} {u f : ℕ → LiftPoint → E}
    (hu : WaveClass s P α u) (hf : WaveClass s P α f) (hc : 0 < c)
    (hP : ∀ n x, x ∈ s.domain →
      P n x ≤ Real.exp (-c * (g.coordinate n x - 1 / 2) ^ 2 * g.length n))
    (hu_smooth : ∀ n, ContDiffOn ℝ ∞ (u n) {x | g.coordinate n x ∈ Ioo (0 : ℝ) 1})
    (hf_smooth : ∀ n, ContDiff ℝ ∞ (f n))
    {h a b : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2) (ha : 0 < a)
    (p : ℕ → SpaceTime)
    (hp : ∀ n, 4 ≤ n → scaledRadial n (p n) ∈ annulus a b ∧ |(p n).1| ≤ 1 ∧
      physicalLift h n (p n) ∈ s.domain) (m : ℕ) (N : ℝ) :
    (fun n => iteratedFDeriv ℝ m (g.error u f n ∘ physicalLift h n) (p n)) =O[atTop]
      (fun n => ChartScales.Q n ^ N) := by
  obtain ⟨C, hC, hb⟩ := g.error_physical_bound edges scales hu hf hc hP hu_smooth hf_smooth
    hh hh1 ha (b := b) m N
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hQ := ChartScales.Q_pos n
  have hpn := hp n hn
  have hh := hb n hn (p n) hpn.1 hpn.2.1 hpn.2.2 (ChartScales.Q n) hQ
    (by linarith) (by linarith)
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hQ N)] using hh

/-- The same result for the actual oscillatory carrier. The phase estimates
are the primitive estimates consumed by `carrier_class_physical_bound`.
@isnad1 id=ex.12h17v.s12.640fca3698f0 from=translated src=- shape=3327dc4f vocab=ed3257e3
-/
theorem error_carrier_physical_bound {s : StripData LiftPoint} (g : SlotFamily s)
    (edges : FlatEdges s) (scales : BandScaleControl s)
    {P : ℕ → LiftPoint → ℝ} {α c : ℝ} {u f : ℕ → LiftPoint → ℂ}
    (hu : WaveClass s P α u) (hf : WaveClass s P α f) (hc : 0 < c)
    (hP : ∀ n x, x ∈ s.domain →
      P n x ≤ Real.exp (-c * (g.coordinate n x - 1 / 2) ^ 2 * g.length n))
    (hu_smooth : ∀ n, ContDiffOn ℝ ∞ (u n) {x | g.coordinate n x ∈ Ioo (0 : ℝ) 1})
    (hf_smooth : ∀ n, ContDiff ℝ ∞ (f n))
    {h a b B e H : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2) (ha : 0 < a)
    (hB : 1 ≤ B) (he : 0 ≤ e) (hH : 0 ≤ H) (m : ℕ) (N : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n → ∀ p : SpaceTime,
      scaledRadial n p ∈ annulus a b → |p.1| ≤ 1 → physicalLift h n p ∈ s.domain →
      ∀ q : ℝ, 0 < q → q / 2 ≤ ChartScales.Q n → ChartScales.Q n ≤ 2 * q →
      ∀ (Φ : LiftPoint → ℝ) (j : ℤ), ContDiff ℝ ∞ Φ → |(j : ℝ)| ≤ H →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i Φ (physicalLift h n p)‖ ≤
        B * ChartScales.S n ^ e * ChartScales.Q n ^ (-1 : ℝ)) →
      ‖iteratedFDeriv ℝ m
        ((fun y => g.error u f n y * character ((ChartScales.carrier h n : ℝ) * (j : ℝ)) (Φ y)) ∘
          physicalLift h n) p‖ ≤ C * q ^ N := by
  obtain ⟨A, hA, hab⟩ := g.error_stripped_bound edges scales hu hf hc hP m (N + waveLoss h m)
  obtain ⟨C, hC, hb⟩ := carrier_class_physical_bound (b := b) hh hh1 ha m
    (N + waveLoss h m) 0 e A B H hA hB he hH
  refine ⟨C, hC, fun n hn p hp ht hd q hq hlo hhi Φ j hΦ hj hΦb => ?_⟩
  have hh := hb n hn p hp ht q hq hlo hhi (g.error u f n) Φ j
    (g.error_contDiff_of_slot hu_smooth hf_smooth n) hΦ hj (fun i hi => by
      simpa only [Real.rpow_zero, mul_one] using hab n (physicalLift h n p) hd i hi) hΦb
  simpa only [add_sub_cancel_right] using hh

/-- Version with the manuscript's actual native phase, polar charts and
rounded carrier. No phase-derivative hypothesis replaces the base-field jets.
@isnad1 id=ex.15h20v.s12.18fd13f781d5 from=translated src=- shape=60f4321b vocab=f0acaefe
-/
theorem error_native_carrier_physical_bound {s : StripData LiftPoint} (g : SlotFamily s)
    (edges : FlatEdges s) (scales : BandScaleControl s)
    {Penv : ℕ → LiftPoint → ℝ} {α c : ℝ} {u f : ℕ → LiftPoint → ℂ}
    (hu : WaveClass s Penv α u) (hf : WaveClass s Penv α f) (hc : 0 < c)
    (hPenv : ∀ n x, x ∈ s.domain →
      Penv n x ≤ Real.exp (-c * (g.coordinate n x - 1 / 2) ^ 2 * g.length n))
    (hu_smooth : ∀ n, ContDiffOn ℝ ∞ (u n) {x | g.coordinate n x ∈ Ioo (0 : ℝ) 1})
    (hf_smooth : ∀ n, ContDiff ℝ ∞ (f n))
    {h a b Z r0 P B dBase H : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2) (ha : 0 < a)
    (hZ : 0 ≤ Z) (hr0 : 0 ≤ r0) (hP : 1 ≤ P) (hB : 1 ≤ B) (hdBase : 0 ≤ dBase)
    (hH : 0 ≤ H) (m : ℕ) (N : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n → ∀ w : SpaceTime,
      scaledRadial n w ∈ annulus a b → |w.1| ≤ 1 → physicalLift h n w ∈ s.domain →
      ‖liftZT (physicalLift h n w)‖ ≤ Z →
      ∀ q : ℝ, 0 < q → q / 2 ≤ ChartScales.Q n → ChartScales.Q n ≤ 2 * q →
      ∀ (chart : PolarCharts.Index) (center : Plane) (p pz x0 : ℝ),
      |p| ≤ P → |pz| ≤ P → |x0| ≤ P →
      |etaCoordinate (nativeGraph h n w - center)| ≤ r0 →
      ∀ (F G : Slow → ℝ) (j : ℤ), ContDiff ℝ ∞ F → ContDiff ℝ ∞ G → |(j : ℝ)| ≤ H →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i F
        (slotMap (PolarCharts.chart a chart) (ChartScales.timeCoefficient h n) center r0
          (physicalLift h n w)).1‖ ≤ B * ChartScales.S n ^ dBase) →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i G
        (slotMap (PolarCharts.chart a chart) (ChartScales.timeCoefficient h n) center r0
          (physicalLift h n w)).1‖ ≤ B * ChartScales.S n ^ dBase) →
      ‖iteratedFDeriv ℝ m
        ((fun y => g.error u f n y * character ((ChartScales.carrier h n : ℝ) * (j : ℝ))
          (liftedPhase (PolarCharts.chart a chart) h n center r0 p pz x0 F G y)) ∘
          physicalLift h n) w‖ ≤ C * q ^ N := by
  obtain ⟨A, hA, hab⟩ := g.error_stripped_bound edges scales hu hf hc hPenv m (N + waveLoss h m)
  obtain ⟨C, hC, hb⟩ := native_carrier_physical_bound (b := b) hh hh1 ha hZ hr0 hP hB hdBase m
    (N + waveLoss h m) 0 A H hA hH
  refine ⟨C, hC, fun n hn w hw ht hd hz q hq hlo hhi chart center p pz x0 hp hpz hx0 hslot
    F G j hF hG hj hFb hGb => ?_⟩
  have hh := hb n hn w hw ht hz q hq hlo hhi chart center p pz x0 hp hpz hx0 hslot
    (g.error u f n) F G j (g.error_contDiff_of_slot hu_smooth hf_smooth n) hF hG hj (fun i hi => by
      simpa only [Real.rpow_zero, mul_one] using hab n (physicalLift h n w) hd i hi) hFb hGb
  simpa only [add_sub_cancel_right] using hh

end SlotFamily

/-! ## The two summands separately -/

namespace SlotFamily

noncomputable def derivativeError {s : StripData D} (g : SlotFamily s)
    (u : ℕ → D → E) (n : ℕ) (x : D) : E :=
  ((g.length n)⁻¹ * deriv profile (g.coordinate n x)) • u n x

noncomputable def omittedSource {s : StripData D} (g : SlotFamily s)
    (f : ℕ → D → E) (n : ℕ) (x : D) : E :=
  (1 - profile (g.coordinate n x)) • f n x

/--
@isnad1 id=eq.0h8v.s6.6c1bccfa6b7a from=translated src=- shape=204555a7 vocab=a01a8d72
-/
theorem error_eq_sum {s : StripData D} (g : SlotFamily s) (u f : ℕ → D → E)
    (n : ℕ) (x : D) :
    g.error u f n x = g.derivativeError u n x + g.omittedSource f n x := rfl

private theorem jet_eq_zero_of_eventually {u : D → E} {x : D}
    (he : u =ᶠ[𝓝 x] fun _ => 0) (j : ℕ) : iteratedFDeriv ℝ j u x = 0 := by
  have he' : u =ᶠ[𝓝[univ] x] fun _ => 0 := by simpa only [nhdsWithin_univ] using he
  simpa only [iteratedFDerivWithin_univ, iteratedFDeriv_fun_zero, Pi.zero_apply] using
    he'.iteratedFDerivWithin_eq (𝕜 := ℝ) he.self_of_nhds j

/--
@isnad1 id=le.0h7v.s8.daadd677a4af from=translated src=- shape=d6f71bbf vocab=058e3894
-/
theorem derivativeError_jet_support {s : StripData D} (g : SlotFamily s)
    (u : ℕ → D → E) (n j : ℕ) :
    support (iteratedFDeriv ℝ j (g.derivativeError u n)) ⊆
      {x | 1 / 5 ≤ |g.coordinate n x - 1 / 2| ∧ |g.coordinate n x - 1 / 2| ≤ 1 / 3} := by
  classical
  intro x hx
  change iteratedFDeriv ℝ j (g.derivativeError u n) x ≠ 0 at hx
  have hzero (hv : deriv profile =ᶠ[𝓝 (g.coordinate n x)] fun _ => 0) : False := by
    apply hx
    apply jet_eq_zero_of_eventually (j := j)
    have hcomp := hv.comp_tendsto (g.coordinate_contDiff n).continuous.continuousAt
    filter_upwards [hcomp] with y hy
    have hy' : deriv profile (g.coordinate n y) = 0 := hy
    simp [derivativeError, hy']
  constructor
  · by_contra ht
    apply hzero
    filter_upwards [(profile_eventually_one (lt_of_not_ge ht)).deriv] with y hy
    simpa using hy
  · by_contra ht
    apply hzero
    filter_upwards [(profile_eventually_zero (lt_of_not_ge ht)).deriv] with y hy
    simpa using hy

/-- Both transition collars, with the exact normalized slot endpoints. This
holds for every actual parameter jet, without any regularity needed of `u`
where the multiplier vanishes on a neighborhood.
@isnad1 id=mem.1h8v.s9.c65fa5052b78 from=translated src=- shape=03d83b88 vocab=33bb9b87
-/
theorem derivativeError_jet_near_ends {s : StripData D} (g : SlotFamily s)
    (u : ℕ → D → E) (n j : ℕ) {x : D}
    (hx : iteratedFDeriv ℝ j (g.derivativeError u n) x ≠ 0) :
    g.coordinate n x ∈ Icc (1 / 6 : ℝ) (3 / 10) ∪ Icc (7 / 10 : ℝ) (5 / 6) := by
  have hb := g.derivativeError_jet_support u n j hx
  change 1 / 5 ≤ |g.coordinate n x - 1 / 2| ∧ |g.coordinate n x - 1 / 2| ≤ 1 / 3 at hb
  rcases le_total (g.coordinate n x) (1 / 2) with h | h
  · rw [abs_of_nonpos (by linarith)] at hb
    left
    constructor <;> linarith [hb.1, hb.2]
  · rw [abs_of_nonneg (by linarith)] at hb
    right
    constructor <;> linarith [hb.1, hb.2]

/--
@isnad1 id=le.0h7v.s8.3d9ce5ae47cd from=translated src=- shape=3cbe9019 vocab=1e7b7708
-/
theorem omittedSource_jet_support {s : StripData D} (g : SlotFamily s)
    (f : ℕ → D → E) (n j : ℕ) :
    support (iteratedFDeriv ℝ j (g.omittedSource f n)) ⊆
      {x | 1 / 5 ≤ |g.coordinate n x - 1 / 2|} := by
  intro x hx
  change 1 / 5 ≤ |g.coordinate n x - 1 / 2|
  by_contra ht
  apply hx
  apply jet_eq_zero_of_eventually (j := j)
  have hcomp := (profile_eventually_one (lt_of_not_ge ht)).comp_tendsto
    (g.coordinate_contDiff n).continuous.continuousAt
  filter_upwards [hcomp] with y hy
  have hy' : profile (g.coordinate n y) = 1 := hy
  simp [omittedSource, hy']

/--
@isnad1 id=ex.3h11v.s8.1712d21f91fd from=translated src=- shape=34cd2c49 vocab=425877f6
-/
theorem derivativeError_gaussian_bound {s : StripData D} (g : SlotFamily s)
    (edges : FlatEdges s) (scales : BandScaleControl s)
    {P : ℕ → D → ℝ} {α c : ℝ} {u : ℕ → D → E}
    (hu : WaveClass s P α u) (hc : 0 < c)
    (hP : ∀ n x, x ∈ s.domain →
      P n x ≤ Real.exp (-c * (g.coordinate n x - 1 / 2) ^ 2 * g.length n))
    (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ n x, x ∈ s.domain → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (g.derivativeError u n) x‖ ≤
        C * (1 + ChartScales.S n) ^ d *
          Real.exp (-(c * g.length_scale / 50) * ChartScales.S n) := by
  have hz : WaveClass s P α (fun _ _ => (0 : E)) := MemClass.zero hu.weight_nonneg
  have he : g.error u (fun _ _ => (0 : E)) = g.derivativeError u := by
    funext n x
    simp only [error, cutoffError, derivativeError, smul_zero, add_zero]
  have hb := g.error_gaussian_bound edges scales hu hz hc hP m
  rwa [he] at hb

/--
@isnad1 id=ex.3h11v.s8.278bf7909f6d from=translated src=- shape=34cd2c49 vocab=087268b2
-/
theorem omittedSource_gaussian_bound {s : StripData D} (g : SlotFamily s)
    (edges : FlatEdges s) (scales : BandScaleControl s)
    {P : ℕ → D → ℝ} {α c : ℝ} {f : ℕ → D → E}
    (hf : WaveClass s P α f) (hc : 0 < c)
    (hP : ∀ n x, x ∈ s.domain →
      P n x ≤ Real.exp (-c * (g.coordinate n x - 1 / 2) ^ 2 * g.length n))
    (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ n x, x ∈ s.domain → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (g.omittedSource f n) x‖ ≤
        C * (1 + ChartScales.S n) ^ d *
          Real.exp (-(c * g.length_scale / 50) * ChartScales.S n) := by
  have hz : WaveClass s P α (fun _ _ => (0 : E)) := MemClass.zero hf.weight_nonneg
  have he : g.error (fun _ _ => (0 : E)) f = g.omittedSource f := by
    funext n x
    simp only [error, cutoffError, omittedSource, smul_zero, zero_add]
  have hb := g.error_gaussian_bound edges scales hz hf hc hP m
  rwa [he] at hb

/-- Full all-gain specialization to the actually constructed reference
Gaussian envelope. Only the proved original wave classes are inputs.
@isnad1 id=unweight.4h12v.s7.5d964b48a55a from=translated src=- shape=18e2ad75 vocab=6c81b3cc
-/
theorem reference_error_all_gains {s : StripData D} (g : SlotFamily s)
    (edges : FlatEdges s) (scales : BandScaleControl s)
    {lam v α : ℝ} (hlam : 0 < lam) (hv : 0 < v) {u f : ℕ → D → E}
    (hu : WaveClass s (fun n x => referenceSlotEnvelope lam v (g.length n) (g.coordinate n x)) α u)
    (hf : WaveClass s (fun n x => referenceSlotEnvelope lam v (g.length n) (g.coordinate n x)) α f)
    (N : ℝ) : UnweightedClass s N (g.error u f) := by
  have hm := GaussianEnvelope.referenceMinSlope_pos hlam hv
  apply g.error_all_gains edges scales hu hf
    (c := v * GaussianEnvelope.referenceMinSlope lam v / 2) (by positivity)
  intro n x _
  exact referenceSlotEnvelope_bound hlam hv (g.length_pos n) (g.coordinate n x)

end SlotFamily

end NavierStokes.GaussianTailFlat
