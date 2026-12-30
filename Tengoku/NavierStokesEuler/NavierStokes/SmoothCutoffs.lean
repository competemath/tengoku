import Tengoku.Seed.Analysis.Calculus.BumpFunction.InnerProduct
import Tengoku.Seed.Analysis.Calculus.Deriv.Support
import Tengoku.Seed.Analysis.Calculus.IteratedDeriv.Lemmas
import Tengoku.Seed.Analysis.Normed.Group.Bounded
import Tengoku.Seed.Tactic.FieldSimp
import Tengoku.Seed.Tactic.Linarith
import Tengoku.Seed.Tactic.NormNum
import Tengoku.Seed.Tactic.Positivity
import Tengoku.Seed.Tactic.Ring

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Constructed smooth cutoffs for the diagonal sum and time switch

The fixed cutoff is an actual Mathlib `ContDiffBump`, centered at zero, with
inner radius `1/2` and outer radius `1`. Smoothness below is `C^∞`, written `∞`;
no analyticity assertion is made. The scaled cutoff and time switch are explicit
functions obtained from that bump. No convergence or PDE claim is encoded here.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace NavierStokes.SmoothCutoffs

def cutoffBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def cutoff : ℝ → ℝ := cutoffBump

/--
@isnad1 id=contdiff.0h0v.s5.245cfc3e294d from=translated src=- shape=3cea26be vocab=bcb3de3e
-/
theorem cutoff_contDiff : ContDiff ℝ ∞ cutoff := cutoffBump.contDiff

/--
@isnad1 id=mem.0h1v.s4.e64b2b50308f from=translated src=- shape=828ff9db vocab=ef2ea183
-/
theorem cutoff_mem_Icc (x : ℝ) : cutoff x ∈ Icc (0 : ℝ) 1 :=
  ⟨cutoffBump.nonneg, cutoffBump.le_one⟩

/--
@isnad1 id=eq.1h1v.s5.76b48cf1bc8e from=translated src=- shape=7f1c967e vocab=e5faf035
-/
theorem cutoff_one_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) : cutoff x = 1 := by
  apply cutoffBump.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, cutoffBump] using hx

/--
@isnad1 id=eq.1h1v.s4.5b02d0b5d866 from=translated src=- shape=7a8068be vocab=8d4a355d
-/
theorem cutoff_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : cutoff x = 0 := by
  apply cutoffBump.zero_of_le_dist
  simpa [Real.dist_eq, cutoffBump] using hx

/--
@isnad1 id=eq.1h1v.s4.c774fae1dec5 from=translated src=- shape=97c35add vocab=df0d62c4
-/
theorem cutoff_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : cutoff x = 0 :=
  cutoff_zero_of_one_le_abs (hx.trans (le_abs_self x))

/--
@isnad1 id=eq.0h0v.s4.7b608d28db3c from=translated src=- shape=66c352d6 vocab=08213543
-/
theorem cutoff_support : support cutoff = Ioo (-1 : ℝ) 1 := by
  change support (cutoffBump : ℝ → ℝ) = _
  rw [cutoffBump.support_eq]
  ext x
  simp [Metric.mem_ball, cutoffBump, abs_lt]

/--
@isnad1 id=eq.0h0v.s4.d8c32b0107d3 from=translated src=- shape=66c352d6 vocab=f7cf7e73
-/
theorem cutoff_tsupport : tsupport cutoff = Icc (-1 : ℝ) 1 := by
  change tsupport (cutoffBump : ℝ → ℝ) = _
  rw [cutoffBump.tsupport_eq]
  ext x
  simp [Metric.mem_closedBall, cutoffBump, abs_le]

/--
@isnad1 id=hascompa.0h0v.s3.e8422cc682d4 from=translated src=- shape=e3d48bcb vocab=98fe914c
-/
theorem cutoff_hasCompactSupport : HasCompactSupport cutoff :=
  cutoffBump.hasCompactSupport

/--
@isnad1 id=eventual.1h1v.s5.07e7ebb44892 from=translated src=- shape=20e10d12 vocab=06064fde
-/
theorem cutoff_eventually_one {x : ℝ} (hx : |x| < 1 / 2) :
    cutoff =ᶠ[𝓝 x] (fun _ => 1) := by
  apply cutoffBump.eventuallyEq_one_of_mem_ball
  simpa [Metric.mem_ball, cutoffBump] using hx

/--
@isnad1 id=eventual.1h1v.s5.607357fa2685 from=translated src=- shape=e6e6a811 vocab=08a70e1c
-/
theorem cutoff_eventually_zero {x : ℝ} (hx : 1 < |x|) :
    cutoff =ᶠ[𝓝 x] (fun _ => 0) := by
  apply notMem_tsupport_iff_eventuallyEq.mp
  rw [cutoff_tsupport]
  intro hmem
  exact (not_le_of_gt hx) (abs_le.mpr hmem)

/--
@isnad1 id=eventual.0h0v.s4.35a02e1cf92d from=translated src=- shape=a5833db6 vocab=a77dc868
-/
theorem cutoff_eventually_one_at_zero : cutoff =ᶠ[𝓝 0] (fun _ => 1) :=
  cutoff_eventually_one (by norm_num)

/--
@isnad1 id=eq.0h2v.s5.f7fbf549e18f from=translated src=- shape=f47bc39f vocab=53fd09fe
-/
theorem iteratedDeriv_const_succ (n : ℕ) (c : ℝ) :
    iteratedDeriv (n + 1) (fun _ : ℝ => c) = (fun _ => 0) := by
  induction n with
  | zero =>
      ext x
      simp [iteratedDeriv_succ]
  | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      ext x
      simp

/--
@isnad1 id=eq.1h2v.s6.8351d7bd2205 from=translated src=- shape=0dd28721 vocab=c0a5140a
-/
theorem cutoff_iteratedDeriv_zero_inside (n : ℕ) {x : ℝ} (hx : |x| < 1 / 2) :
    iteratedDeriv (n + 1) cutoff x = 0 := by
  rw [(cutoff_eventually_one hx).iteratedDeriv_eq (n + 1), iteratedDeriv_const_succ]

/--
@isnad1 id=eq.1h2v.s5.fbbbad7fe30d from=translated src=- shape=089f3301 vocab=a2cf1be8
-/
theorem cutoff_iteratedDeriv_zero_outside (n : ℕ) {x : ℝ} (hx : 1 < |x|) :
    iteratedDeriv (n + 1) cutoff x = 0 := by
  rw [(cutoff_eventually_zero hx).iteratedDeriv_eq (n + 1), iteratedDeriv_const_succ]

/-- Every positive-order derivative is supported in a fixed collar away from zero.
@isnad1 id=le.0h1v.s6.76de743c0146 from=translated src=- shape=d09b876f vocab=c0930415
-/
theorem cutoff_iteratedDeriv_support (n : ℕ) :
    support (iteratedDeriv (n + 1) cutoff) ⊆ {x : ℝ | 1 / 2 ≤ |x| ∧ |x| ≤ 1} := by
  intro x hx
  change iteratedDeriv (n + 1) cutoff x ≠ 0 at hx
  constructor
  · by_contra h
    exact hx (cutoff_iteratedDeriv_zero_inside n (lt_of_not_ge h))
  · by_contra h
    exact hx (cutoff_iteratedDeriv_zero_outside n (lt_of_not_ge h))

/--
@isnad1 id=le.0h1v.s6.0e939703fa25 from=translated src=- shape=d09b876f vocab=ff3c820e
-/
theorem cutoff_iteratedDeriv_tsupport (n : ℕ) :
    tsupport (iteratedDeriv (n + 1) cutoff) ⊆ {x : ℝ | 1 / 2 ≤ |x| ∧ |x| ≤ 1} := by
  apply closure_minimal (cutoff_iteratedDeriv_support n)
  exact (isClosed_le continuous_const continuous_abs).inter
    (isClosed_le continuous_abs continuous_const)

/--
@isnad1 id=hascompa.0h1v.s4.fea49f884ead from=translated src=- shape=d6a36d95 vocab=d96d6afe
-/
theorem cutoff_iteratedDeriv_hasCompactSupport (n : ℕ) :
    HasCompactSupport (iteratedDeriv n cutoff) := by
  induction n with
  | zero => simpa using cutoff_hasCompactSupport
  | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv

/--
@isnad1 id=ex.0h1v.s5.ab431b28982c from=translated src=- shape=7b9199a9 vocab=083fdbd1
-/
theorem cutoff_iteratedDeriv_bounded (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |iteratedDeriv n cutoff x| ≤ C := by
  obtain ⟨C, hC⟩ := (cutoff_iteratedDeriv_hasCompactSupport n).exists_bound_of_continuous
    (cutoff_contDiff.continuous_iteratedDeriv n (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have hx : |iteratedDeriv n cutoff x| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC x
  exact hx.trans (le_max_left _ _)

def scaledCutoff (a : ℝ) : ℝ → ℝ := fun q => cutoff (a * q)

/--
@isnad1 id=contdiff.0h1v.s5.26a44f80d467 from=translated src=- shape=0fc4d29f vocab=5a72a965
-/
theorem scaledCutoff_contDiff (a : ℝ) : ContDiff ℝ ∞ (scaledCutoff a) :=
  cutoff_contDiff.comp (contDiff_const.mul contDiff_id)

/--
@isnad1 id=mem.0h2v.s4.fa78d8a7d769 from=translated src=- shape=2e184271 vocab=be8b7ee5
-/
theorem scaledCutoff_mem_Icc (a q : ℝ) : scaledCutoff a q ∈ Icc (0 : ℝ) 1 :=
  cutoff_mem_Icc (a * q)

/--
@isnad1 id=eq.1h2v.s5.2e962436feeb from=translated src=- shape=c4838bad vocab=12d51068
-/
theorem scaledCutoff_one_of_abs_le {a q : ℝ} (hq : |a * q| ≤ 1 / 2) :
    scaledCutoff a q = 1 := cutoff_one_of_abs_le hq

/--
@isnad1 id=eq.1h2v.s5.ab8b008e85b4 from=translated src=- shape=f3e0d1f6 vocab=e2fa8115
-/
theorem scaledCutoff_zero_of_one_le_abs {a q : ℝ} (hq : 1 ≤ |a * q|) :
    scaledCutoff a q = 0 := cutoff_zero_of_one_le_abs hq

/--
@isnad1 id=eq.2h2v.s5.95e13a1c3324 from=translated src=- shape=566e0c6a vocab=1b82cd1a
-/
theorem scaledCutoff_zero_of_inv_le {a q : ℝ} (ha : 0 < a) (hq : 1 / a ≤ q) :
    scaledCutoff a q = 0 := by
  apply cutoff_zero_of_one_le
  have hprod := (div_le_iff₀ ha).mp hq
  nlinarith

/--
@isnad1 id=hascompa.1h1v.s4.0df59e531353 from=translated src=- shape=aa37abb2 vocab=9015aee5
-/
theorem scaledCutoff_hasCompactSupport {a : ℝ} (ha : a ≠ 0) :
    HasCompactSupport (scaledCutoff a) := by
  change HasCompactSupport (fun x => cutoff (a * x))
  have hc : HasCompactSupport (fun x : ℝ => cutoff (a • x)) :=
    cutoff_hasCompactSupport.comp_smul (G₀ := ℝ) (c := a) ha
  simpa only [smul_eq_mul] using hc

/--
@isnad1 id=eventual.1h2v.s6.ea1d4210c97f from=translated src=- shape=5d7cf6fa vocab=400f1e8e
-/
theorem scaledCutoff_eventually_one {a q : ℝ} (hq : |a * q| < 1 / 2) :
    scaledCutoff a =ᶠ[𝓝 q] (fun _ => 1) :=
  (cutoff_eventually_one hq).comp_tendsto
    (continuous_const.mul continuous_id).continuousAt

/--
@isnad1 id=eventual.1h2v.s5.19f0369d0768 from=translated src=- shape=b143308c vocab=210e3fce
-/
theorem scaledCutoff_eventually_zero {a q : ℝ} (hq : 1 < |a * q|) :
    scaledCutoff a =ᶠ[𝓝 q] (fun _ => 0) :=
  (cutoff_eventually_zero hq).comp_tendsto
    (continuous_const.mul continuous_id).continuousAt

/--
@isnad1 id=eventual.0h1v.s4.1c87e56c3d06 from=translated src=- shape=988e3350 vocab=7596f89d
-/
theorem scaledCutoff_eventually_one_at_zero (a : ℝ) :
    scaledCutoff a =ᶠ[𝓝 0] (fun _ => 1) :=
  scaledCutoff_eventually_one (by simp)

/-- Every finite list of stage cutoffs has a common plateau around zero.
@isnad1 id=eventual.0h3v.s5.a8ff58cfcfd6 from=translated src=- shape=d16db290 vocab=ef355390
-/
theorem finite_scaledCutoffs_eventually_one {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ∀ᶠ q in 𝓝 0, ∀ i ∈ s, scaledCutoff (a i) q = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      filter_upwards [ih, scaledCutoff_eventually_one_at_zero (a i)] with q hq hqi
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hqi
      · exact hq j hj

/-- If the scales diverge, a common neighborhood of each positive `q₀` meets
only finitely many stage cutoffs. The neighborhood is explicitly `q > q₀/2`.
@isnad1 id=ex.2h2v.s6.f2e28fd73c91 from=translated src=- shape=6e399a7b vocab=ce3f07ad
-/
theorem scaledCutoffs_zero_on_common_neighborhood (a : ℕ → ℝ)
    (ha : Tendsto a atTop atTop) {q₀ : ℝ} (hq₀ : 0 < q₀) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℝ, q₀ / 2 < q → scaledCutoff (a n) q = 0 := by
  have htail : ∀ᶠ n in atTop, (2 / q₀ : ℝ) ≤ a n :=
    ha.eventually (eventually_ge_atTop (2 / q₀))
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  refine ⟨N, fun n hn q hq => ?_⟩
  have ha' : 0 < a n := lt_of_lt_of_le (div_pos (by norm_num) hq₀) (hN n hn)
  apply cutoff_zero_of_one_le
  calc
    (1 : ℝ) = (2 / q₀) * (q₀ / 2) := by field_simp
    _ ≤ a n * q := mul_le_mul (hN n hn) hq.le (half_pos hq₀).le ha'.le

/-- The exact all-order chain rule for the scale used in Sections 7 and 11.
@isnad1 id=eq.0h2v.s6.ed561f914c1c from=translated src=- shape=0e02b9ed vocab=7feedd9f
-/
theorem scaledCutoff_iteratedDeriv (a : ℝ) (n : ℕ) :
    iteratedDeriv n (scaledCutoff a) =
      fun q => a ^ n * iteratedDeriv n cutoff (a * q) :=
  iteratedDeriv_comp_const_mul
    (cutoff_contDiff.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))) a

/--
@isnad1 id=le.0h2v.s6.8e6dd0062a85 from=translated src=- shape=f7eb1106 vocab=d87cc7a9
-/
theorem scaledCutoff_iteratedDeriv_support (a : ℝ) (n : ℕ) :
    support (iteratedDeriv (n + 1) (scaledCutoff a)) ⊆
      {q : ℝ | 1 / 2 ≤ |a * q| ∧ |a * q| ≤ 1} := by
  intro q hq
  change iteratedDeriv (n + 1) (scaledCutoff a) q ≠ 0 at hq
  rw [scaledCutoff_iteratedDeriv] at hq
  apply cutoff_iteratedDeriv_support n
  change iteratedDeriv (n + 1) cutoff (a * q) ≠ 0
  intro hz
  exact hq (by simp [hz])

/-- Powers of the scale on derivative support are bounded by powers of `q⁻¹`.
@isnad1 id=le.3h4v.s6.c6b6f5fb9f57 from=translated src=- shape=dfd62981 vocab=341dfc0c
-/
theorem scale_power_bound {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) (n b : ℕ)
    (hs : iteratedDeriv (n + 1) (scaledCutoff a) q ≠ 0) :
    a ^ b ≤ (1 / q) ^ b := by
  have hup := (scaledCutoff_iteratedDeriv_support a n hs).2
  rw [abs_of_nonneg (mul_nonneg ha hq.le)] at hup
  exact pow_le_pow_left₀ ha ((le_div_iff₀ hq).mpr hup) b

/-- Uniform scale-independent derivative loss used by the diagonal cutoff argument.
@isnad1 id=ex.0h1v.s7.3ff249555ffe from=translated src=- shape=08aed08d vocab=fe9959c0
-/
theorem scaledCutoff_iteratedDeriv_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a q : ℝ, 0 ≤ a → 0 < q →
      |iteratedDeriv (n + 1) (scaledCutoff a) q| ≤ C * (1 / q) ^ (n + 1) := by
  obtain ⟨C, hC, hbound⟩ := cutoff_iteratedDeriv_bounded (n + 1)
  refine ⟨C, hC, fun a q ha hq => ?_⟩
  by_cases hz : iteratedDeriv (n + 1) (scaledCutoff a) q = 0
  · rw [hz, abs_zero]
    positivity
  · have hpow := scale_power_bound ha hq n (n + 1) hz
    rw [scaledCutoff_iteratedDeriv, abs_mul, abs_of_nonneg (pow_nonneg ha _)]
    calc
      _ ≤ a ^ (n + 1) * C := mul_le_mul_of_nonneg_left (hbound (a * q)) (pow_nonneg ha _)
      _ ≤ (1 / q) ^ (n + 1) * C := mul_le_mul_of_nonneg_right hpow hC
      _ = _ := mul_comm _ _

/-- Zero near time zero, and one for every time at least `3/4`.-/
def timeSwitch (t : ℝ) : ℝ := 1 - scaledCutoff (4 / 3) t

/--
@isnad1 id=contdiff.0h0v.s5.444d2d501e3c from=translated src=- shape=3cea26be vocab=6597819f
-/
theorem timeSwitch_contDiff : ContDiff ℝ ∞ timeSwitch :=
  contDiff_const.sub (scaledCutoff_contDiff (4 / 3))

/--
@isnad1 id=mem.0h1v.s4.d701da843c4f from=translated src=- shape=828ff9db vocab=b15d9608
-/
theorem timeSwitch_mem_Icc (t : ℝ) : timeSwitch t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hlo, hhi⟩ := scaledCutoff_mem_Icc (4 / 3) t
  unfold timeSwitch
  constructor <;> linarith

/--
@isnad1 id=eq.1h1v.s5.f806baa4fb98 from=translated src=- shape=7f1c967e vocab=c7fed589
-/
theorem timeSwitch_zero_of_abs_le {t : ℝ} (ht : |t| ≤ 3 / 8) : timeSwitch t = 0 := by
  have hs : |(4 / 3 : ℝ) * t| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    linarith
  simp [timeSwitch, scaledCutoff_one_of_abs_le hs]

/--
@isnad1 id=eq.1h1v.s5.502417aef5cf from=translated src=- shape=c1676f1c vocab=0f6fcebd
-/
theorem timeSwitch_one_of_three_quarters_le {t : ℝ} (ht : 3 / 4 ≤ t) :
    timeSwitch t = 1 := by
  have hs : (1 : ℝ) ≤ (4 / 3) * t := by linarith
  simp [timeSwitch, scaledCutoff, cutoff_zero_of_one_le hs]

/--
@isnad1 id=eventual.0h0v.s4.6faf609e4edf from=translated src=- shape=a5833db6 vocab=013fa729
-/
theorem timeSwitch_eventually_zero : timeSwitch =ᶠ[𝓝 0] (fun _ => 0) := by
  filter_upwards [scaledCutoff_eventually_one_at_zero (4 / 3)] with t ht
  simp [timeSwitch, ht]

/--
@isnad1 id=eventual.1h1v.s5.ca4da6fc6984 from=translated src=- shape=b525f8ea vocab=d12b4fdf
-/
theorem timeSwitch_eventually_one {t : ℝ} (ht : 3 / 4 < t) :
    timeSwitch =ᶠ[𝓝 t] (fun _ => 1) := by
  have hs : (1 : ℝ) < |(4 / 3) * t| := by
    have hprod : (1 : ℝ) < (4 / 3) * t := by linarith
    exact hprod.trans_le (le_abs_self _)
  filter_upwards [scaledCutoff_eventually_zero hs] with s hs
  simp [timeSwitch, hs]

/--
@isnad1 id=eq.0h1v.s5.2f5f2a754030 from=translated src=- shape=8acbed18 vocab=ec310000
-/
theorem timeSwitch_iteratedDeriv_at_zero (n : ℕ) :
    iteratedDeriv (n + 1) timeSwitch 0 = 0 := by
  rw [timeSwitch_eventually_zero.iteratedDeriv_eq (n + 1), iteratedDeriv_const_succ]

/--
@isnad1 id=eq.1h2v.s6.530b861c7fd7 from=translated src=- shape=774b9f51 vocab=73cf731a
-/
theorem timeSwitch_iteratedDeriv_late (n : ℕ) {t : ℝ} (ht : 3 / 4 < t) :
    iteratedDeriv (n + 1) timeSwitch t = 0 := by
  rw [(timeSwitch_eventually_one ht).iteratedDeriv_eq (n + 1), iteratedDeriv_const_succ]

/--
@isnad1 id=eq.0h2v.s7.e9b860844f9c from=translated src=- shape=e65e3e8e vocab=d23251de
-/
theorem timeSwitch_iteratedDeriv_formula (n : ℕ) (t : ℝ) :
    iteratedDeriv (n + 1) timeSwitch t =
      -((4 / 3 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) cutoff ((4 / 3) * t)) := by
  unfold timeSwitch
  rw [iteratedDeriv_const_sub (Nat.succ_pos n) (1 : ℝ)]
  change iteratedDeriv (n + 1) (fun s => -(scaledCutoff (4 / 3) s)) t = _
  rw [iteratedDeriv_fun_neg, scaledCutoff_iteratedDeriv]

/-- On the physical half-line, all nonzero positive derivatives lie in `[3/8,3/4]`.
@isnad1 id=and.2h2v.s6.14791fe60eae from=translated src=- shape=ae8ce1a3 vocab=5be8d292
-/
theorem timeSwitch_iteratedDeriv_support_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hs : iteratedDeriv (n + 1) timeSwitch t ≠ 0) :
    3 / 8 ≤ t ∧ t ≤ 3 / 4 := by
  have hcut : iteratedDeriv (n + 1) cutoff ((4 / 3) * t) ≠ 0 := by
    intro hz
    apply hs
    rw [timeSwitch_iteratedDeriv_formula, hz]
    simp
  have hb := cutoff_iteratedDeriv_support n hcut
  change 1 / 2 ≤ |(4 / 3 : ℝ) * t| ∧ |(4 / 3 : ℝ) * t| ≤ 1 at hb
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 / 3) * t)] at hb
  constructor <;> linarith [hb.1, hb.2]

end NavierStokes.SmoothCutoffs
