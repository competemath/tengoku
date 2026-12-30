import Tengoku.NavierStokesEuler.NavierStokes.SmoothParameterIntegral
import Tengoku.NavierStokesEuler.NavierStokes.SmoothCutoffs
import Tengoku.Seed.Analysis.Calculus.FDeriv.Extend
import Tengoku.Seed.Analysis.SpecialFunctions.Sqrt
import Tengoku.Seed.Analysis.SpecialFunctions.Integrals.Basic
import Tengoku.Seed.Algebra.Group.EvenFunction

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Descent of an even smooth curve through the square map

The regularized radial derivative is obtained from the integral Hadamard
formula, not from a convergent power series. Its iterates are the genuine
one-sided derivatives of `X ↦ f (sqrt X)`.
-/

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff

namespace NavierStokes.EvenSmoothDescent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

omit [CompleteSpace E] in
/--
@isnad1 id=contdiff.1h3v.s6.55239e404623 from=translated src=- shape=1780986a vocab=d6c6acd5
-/
theorem contDiff_iteratedDeriv {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n f) := by
  simpa only [iteratedDeriv_eq_iterate] using hf.iterate_deriv n

omit [CompleteSpace E] in
/--
@isnad1 id=eq.0h4v.s5.c98d19980f2b from=translated src=- shape=3031b494 vocab=6d080042
-/
theorem iteratedDeriv_iteratedDeriv (f : ℝ → E) (m n : ℕ) :
    iteratedDeriv m (iteratedDeriv n f) = iteratedDeriv (m + n) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

noncomputable def average (f : ℝ → E) (x : ℝ) : E :=
  ∫ t in (0 : ℝ)..1, f (t * x)

omit [CompleteSpace E] in
/--
@isnad1 id=eq.1h5v.s7.85ae3c2b1f3f from=translated src=- shape=20ee5593 vocab=88bffdd7
-/
theorem iteratedDeriv_scale {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (x t : ℝ) :
    iteratedDeriv n (fun y => f (t * y)) x = t ^ n • iteratedDeriv n f (t * x) :=
  congrFun (iteratedDeriv_comp_const_smul (hf.of_le (nat_le_infty n)) t) x

omit [CompleteSpace E] in
/--
@isnad1 id=continuo.1h3v.s6.5b10ffbd66cf from=translated src=- shape=c8d74d04 vocab=b8e6106c
-/
theorem continuous_scaled_jet {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    Continuous (fun z : ℝ × ℝ => iteratedDeriv n (fun x => f (z.2 * x)) z.1) := by
  simp_rw [iteratedDeriv_scale hf]
  exact (continuous_snd.pow n).smul
    ((hf.continuous_iteratedDeriv n (nat_le_infty n)).comp
      (continuous_snd.mul continuous_fst))

omit [CompleteSpace E] in
/--
@isnad1 id=aestrong.1h4v.s6.7357b198b32b from=translated src=- shape=25e056e3 vocab=234c7962
-/
theorem measurable_scaled_jet {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    AEStronglyMeasurable (fun t => iteratedDeriv n (fun y => f (t * y)) x)
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ((continuous_scaled_jet hf n).comp
    (continuous_const.prodMk continuous_id)).aestronglyMeasurable

omit [CompleteSpace E] in
/--
@isnad1 id=locallyd.1h2v.s6.87cb77f7c638 from=translated src=- shape=ca79cf17 vocab=63ceb041
-/
theorem dominated_scaled_jet {f : ℝ → E} (hf : ContDiff ℝ ∞ f) :
    SmoothParameterIntegral.LocallyDominatedDeriv (fun x t => f (t * x))
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
  intro n x
  have hc : IsCompact (Metric.closedBall x 1 ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
    (continuous_scaled_jet hf n).continuousOn
  refine ⟨1, zero_lt_one, fun _ => C, integrable_const C, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  intro y hy
  exact hC (y, t) ⟨Metric.ball_subset_closedBall hy, ht.1.le, ht.2⟩

omit [CompleteSpace E] in
/--
@isnad1 id=contdiff.1h2v.s6.3a15c1f3788c from=translated src=- shape=009c7fe0 vocab=0fd97ee2
-/
theorem contDiff_average {f : ℝ → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (average f) := by
  change ContDiff ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, f (t * x))
  have hs : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      ContDiff ℝ ∞ (fun x => f (t * x)) :=
    Filter.Eventually.of_forall fun t => hf.comp (contDiff_const.mul contDiff_id)
  simpa only [average, intervalIntegral.integral_of_le zero_le_one] using
    SmoothParameterIntegral.contDiff_integral_of_iteratedDeriv hs
      (measurable_scaled_jet hf) (dominated_scaled_jet hf)

omit [CompleteSpace E] in
/--
@isnad1 id=eq.1h4v.s7.c929c1162131 from=translated src=- shape=8653c24d vocab=1164664b
-/
theorem iteratedDeriv_average {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (average f) x =
      ∫ t in (0 : ℝ)..1, t ^ n • iteratedDeriv n f (t * x) := by
  change iteratedDeriv n (fun y => ∫ t in (0 : ℝ)..1, f (t * y)) x = _
  have hs : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      ContDiff ℝ ∞ (fun x => f (t * x)) :=
    Filter.Eventually.of_forall fun t => hf.comp (contDiff_const.mul contDiff_id)
  have h := SmoothParameterIntegral.iteratedDeriv_integral hs
    (measurable_scaled_jet hf) (dominated_scaled_jet hf) n x
  simp_rw [iteratedDeriv_scale hf] at h
  simpa only [average, intervalIntegral.integral_of_le zero_le_one] using h

/--
@isnad1 id=eq.1h3v.s7.256a0d13be9f from=translated src=- shape=e8579d9d vocab=f3a3a5b6
-/
theorem iteratedDeriv_average_zero {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    iteratedDeriv n (average f) 0 = (1 / ((n : ℝ) + 1)) • iteratedDeriv n f 0 := by
  rw [iteratedDeriv_average hf]
  simp only [mul_zero]
  rw [intervalIntegral.integral_smul_const, integral_pow]
  simp

/--
@isnad1 id=eq.1h3v.s7.1819644b3173 from=translated src=- shape=86d345fe vocab=c5d4bce3
-/
theorem average_deriv_identity {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    x • average (deriv f) x = f x - f 0 := by
  rw [average, intervalIntegral.smul_integral_comp_mul_right, zero_mul, one_mul]
  exact intervalIntegral.integral_deriv_eq_sub
    (fun _ _ => (contDiff_infty_iff_deriv.mp hf).1 _)
    ((contDiff_infty_iff_deriv.mp hf).2.continuous.intervalIntegrable 0 x)

noncomputable def radialDerivative (f : ℝ → E) (x : ℝ) : E :=
  (1 / 2 : ℝ) • average (iteratedDeriv 2 f) x

omit [CompleteSpace E] in
/--
@isnad1 id=contdiff.1h2v.s6.5179a87e0d69 from=translated src=- shape=009c7fe0 vocab=acb1053f
-/
theorem contDiff_radialDerivative {f : ℝ → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (radialDerivative f) :=
  (contDiff_average (contDiff_iteratedDeriv hf 2)).const_smul (1 / 2 : ℝ)

omit [CompleteSpace E] in
/--
@isnad1 id=even.1h2v.s5.2277453ab451 from=translated src=- shape=582a5d5a vocab=d64fab81
-/
theorem even_iteratedDeriv_two {f : ℝ → E} (he : Function.Even f) :
    Function.Even (iteratedDeriv 2 f) := by
  have heq : (fun x => f (-x)) = f := funext he
  intro x
  have h := iteratedDeriv_comp_neg 2 f x
  rw [heq] at h
  simpa using h.symm

omit [CompleteSpace E] in
/--
@isnad1 id=even.1h2v.s5.dffc83611485 from=translated src=- shape=0f40939d vocab=899fcfe2
-/
theorem even_average {f : ℝ → E} (he : Function.Even f) : Function.Even (average f) := by
  intro x
  unfold average
  apply intervalIntegral.integral_congr
  intro t _
  change f (t * (-x)) = f (t * x)
  rw [mul_neg, he]

omit [CompleteSpace E] in
/--
@isnad1 id=even.1h2v.s5.f374a002e34b from=translated src=- shape=0f40939d vocab=650ad2d8
-/
theorem even_radialDerivative {f : ℝ → E} (he : Function.Even f) :
    Function.Even (radialDerivative f) := by
  intro x
  exact congrArg ((1 / 2 : ℝ) • ·) (even_average (even_iteratedDeriv_two he) x)

omit [CompleteSpace E] in
/--
@isnad1 id=eq.1h2v.s6.13276035116b from=translated src=- shape=8c307354 vocab=0f96c208
-/
theorem deriv_zero_of_even {f : ℝ → E} (he : Function.Even f) : deriv f 0 = 0 := by
  have heq : (fun x => f (-x)) = f := funext he
  have h := iteratedDeriv_comp_neg 1 f 0
  rw [heq] at h
  have hn : deriv f 0 = -(deriv f 0) := by simpa using h
  have hz : (2 : ℝ) • deriv f 0 = 0 := by
    calc
      (2 : ℝ) • deriv f 0 = deriv f 0 + deriv f 0 := two_smul ℝ (deriv f 0)
      _ = deriv f 0 + -(deriv f 0) := congrArg (fun v : E => deriv f 0 + v) hn
      _ = 0 := add_neg_cancel _
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

/--
@isnad1 id=eq.2h3v.s7.d2190e079866 from=translated src=- shape=d9f4ee61 vocab=92e148c5
-/
theorem radialDerivative_identity {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (he : Function.Even f) (x : ℝ) :
    (2 * x) • radialDerivative f x = deriv f x := by
  have h := average_deriv_identity (contDiff_infty_iff_deriv.mp hf).2 x
  have htwo : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [radialDerivative, smul_smul, show 2 * x * (1 / 2 : ℝ) = x by ring, htwo]
  simpa only [deriv_zero_of_even he, sub_zero] using h

/--
@isnad1 id=eq.3h3v.s7.2a1e3be6ccc0 from=translated src=- shape=4b08e6a3 vocab=37182005
-/
theorem radialDerivative_eq_div {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (he : Function.Even f) {x : ℝ} (hx : x ≠ 0) :
    radialDerivative f x = (1 / (2 * x)) • deriv f x := by
  have h := congrArg (fun v : E => (2 * x)⁻¹ • v) (radialDerivative_identity hf he x)
  have hne : (2 : ℝ) * x ≠ 0 := mul_ne_zero (by norm_num) hx
  simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul,
    one_div] using h

/--
@isnad1 id=eq.1h3v.s7.05658f31fad0 from=translated src=- shape=ba3ffafb vocab=e1c75627
-/
theorem iteratedDeriv_radialDerivative_zero {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    iteratedDeriv n (radialDerivative f) 0 =
      (1 / (2 * ((n : ℝ) + 1))) • iteratedDeriv (n + 2) f 0 := by
  have ha := contDiff_average (contDiff_iteratedDeriv hf 2)
  change iteratedDeriv n ((1 / 2 : ℝ) • average (iteratedDeriv 2 f)) 0 = _
  rw [iteratedDeriv_const_smul (ha.of_le (nat_le_infty n)).contDiffAt,
    iteratedDeriv_average_zero (contDiff_iteratedDeriv hf 2), iteratedDeriv_iteratedDeriv,
    smul_smul]
  congr 1
  field_simp

noncomputable def descent (f : ℝ → E) (X : ℝ) : E := f (Real.sqrt X)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
/--
@isnad1 id=eq.1h3v.s5.9971a13dd3f5 from=translated src=- shape=f5992329 vocab=27c8853a
-/
theorem descent_square {f : ℝ → E} (he : Function.Even f) (x : ℝ) :
    descent f (x ^ 2) = f x := by
  rw [descent, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, he]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/--
@isnad1 id=continuo.1h2v.s5.d6109c4ce5bd from=translated src=- shape=4545daa6 vocab=79979dcd
-/
theorem continuous_descent {f : ℝ → E} (hf : Continuous f) : Continuous (descent f) :=
  hf.comp Real.continuous_sqrt

/--
@isnad1 id=hasderiv.3h3v.s6.43e76f09feb9 from=translated src=- shape=7ce9bf13 vocab=5f96caf1
-/
theorem hasDerivAt_descent_pos {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (he : Function.Even f) {X : ℝ} (hX : 0 < X) :
    HasDerivAt (descent f) (descent (radialDerivative f) X) X := by
  have hd := ((contDiff_infty_iff_deriv.mp hf).1 (Real.sqrt X)).hasDerivAt.scomp X
    (Real.hasDerivAt_sqrt hX.ne')
  have hs : Real.sqrt X ≠ 0 := (Real.sqrt_pos.mpr hX).ne'
  change HasDerivAt (fun Y => f (Real.sqrt Y)) (radialDerivative f (Real.sqrt X)) X
  rw [radialDerivative_eq_div hf he hs]
  exact hd

/--
@isnad1 id=hasderiv.2h2v.s6.ee5da8a28434 from=translated src=- shape=f41aabc8 vocab=2f5fc942
-/
theorem hasDerivWithinAt_descent_zero {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (he : Function.Even f) :
    HasDerivWithinAt (descent f) (radialDerivative f 0) (Ici 0) 0 := by
  have hd : DifferentiableOn ℝ (descent f) (Ioi 0) :=
    fun X hX => (hasDerivAt_descent_pos hf he hX).differentiableAt.differentiableWithinAt
  have heq : deriv (descent f) =ᶠ[𝓝[>] 0] descent (radialDerivative f) := by
    filter_upwards [self_mem_nhdsWithin] with X hX
    exact (hasDerivAt_descent_pos hf he hX).deriv
  have ht : Tendsto (descent (radialDerivative f)) (𝓝[>] 0)
      (𝓝 (radialDerivative f 0)) := by
    simpa only [descent, Real.sqrt_zero] using
      ((continuous_descent (contDiff_radialDerivative hf).continuous).tendsto 0).mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  exact hasDerivWithinAt_Ici_of_tendsto_deriv hd
    (continuous_descent hf.continuous).continuousAt.continuousWithinAt
    self_mem_nhdsWithin (ht.congr' heq.symm)

/--
@isnad1 id=hasderiv.3h3v.s6.0a2aacc0c28d from=translated src=- shape=77475d40 vocab=60e6c0d3
-/
theorem hasDerivWithinAt_descent {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (he : Function.Even f) {X : ℝ} (hX : X ∈ Ici 0) :
    HasDerivWithinAt (descent f) (descent (radialDerivative f) X) (Ici 0) X := by
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ X from hX) with h | h
  · subst X
    simpa only [descent, Real.sqrt_zero] using hasDerivWithinAt_descent_zero hf he
  · exact (hasDerivAt_descent_pos hf he h).hasDerivWithinAt

noncomputable def radialIterate (f : ℝ → E) (n : ℕ) : ℝ → E :=
  (radialDerivative^[n]) f

omit [CompleteSpace E] in
/--
@isnad1 id=eq.0h2v.s5.b0dc0ce12c8b from=translated src=- shape=66adf5c3 vocab=6816dff6
-/
theorem radialIterate_zero (f : ℝ → E) : radialIterate f 0 = f := rfl

omit [CompleteSpace E] in
/--
@isnad1 id=eq.0h3v.s5.8157720735cb from=translated src=- shape=0fd4dc53 vocab=93d5d27f
-/
theorem radialIterate_succ (f : ℝ → E) (n : ℕ) :
    radialIterate f (n + 1) = radialDerivative (radialIterate f n) :=
  Function.iterate_succ_apply' radialDerivative n f

omit [CompleteSpace E] in
/--
@isnad1 id=eq.0h3v.s5.7514e55e7312 from=translated src=- shape=1ea0ab73 vocab=93d5d27f
-/
theorem radialIterate_succ_right (f : ℝ → E) (n : ℕ) :
    radialIterate f (n + 1) = radialIterate (radialDerivative f) n :=
  Function.iterate_succ_apply radialDerivative n f

omit [CompleteSpace E] in
/--
@isnad1 id=contdiff.1h3v.s6.09c9de1ad69f from=translated src=- shape=f58dc12c vocab=8eaebbc1
-/
theorem contDiff_radialIterate {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (radialIterate f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [radialIterate_succ]; exact contDiff_radialDerivative ih

omit [CompleteSpace E] in
/--
@isnad1 id=even.1h3v.s5.f77259930847 from=translated src=- shape=888affb7 vocab=3a58db9f
-/
theorem even_radialIterate {f : ℝ → E} (he : Function.Even f) (n : ℕ) :
    Function.Even (radialIterate f n) := by
  induction n with
  | zero => exact he
  | succ n ih => rw [radialIterate_succ]; exact even_radialDerivative ih

/-- The iterates of the regularized radial derivative are the actual
one-sided derivatives, including at the origin.
@isnad1 id=eqon.2h3v.s6.b781d7959d59 from=translated src=- shape=90e10b9b vocab=919e1a0c
-/
theorem iteratedDerivWithin_descent {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (he : Function.Even f) (n : ℕ) :
    EqOn (iteratedDerivWithin n (descent f) (Ici 0)) (descent (radialIterate f n)) (Ici 0) := by
  induction n with
  | zero => intro X _; simp only [iteratedDerivWithin_zero, radialIterate_zero]
  | succ n ih =>
    intro X hX
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih hX), radialIterate_succ]
    exact (hasDerivWithinAt_descent (contDiff_radialIterate hf n)
      (even_radialIterate he n) hX).derivWithin (uniqueDiffOn_Ici 0 X hX)

/--
@isnad1 id=contdiff.2h2v.s6.9aa292d365e3 from=translated src=- shape=7b46a127 vocab=12f08fa2
-/
theorem contDiffOn_descent {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (he : Function.Even f) : ContDiffOn ℝ ∞ (descent f) (Ici 0) := by
  apply contDiffOn_of_differentiableOn_deriv
  intro n _ X hX
  exact ((hasDerivWithinAt_descent (contDiff_radialIterate hf n)
    (even_radialIterate he n) hX).congr_of_mem
      (iteratedDerivWithin_descent hf he n) hX).differentiableWithinAt

/--
@isnad1 id=eq.1h3v.s7.cc80093b5fa5 from=translated src=- shape=c124b80a vocab=d5101fb3
-/
theorem radialIterate_at_zero (n : ℕ) {f : ℝ → E} (hf : ContDiff ℝ ∞ f) :
    radialIterate f n 0 =
      ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) • iteratedDeriv (2 * n) f 0 := by
  induction n generalizing f with
  | zero => simp [radialIterate_zero]
  | succ n ih =>
    rw [radialIterate_succ_right, ih (contDiff_radialDerivative hf),
      iteratedDeriv_radialDerivative_zero hf, smul_smul]
    have hi : 2 * n + 2 = 2 * (n + 1) := by omega
    rw [hi]
    congr 1
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n), Nat.factorial_succ n]
    push_cast
    field_simp ; ring

/-- Exact right jets of the descended function.
@isnad1 id=eq.2h3v.s7.ec6192aebf7e from=translated src=- shape=fb99963e vocab=4870fd8b
-/
theorem iteratedDerivWithin_descent_zero {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (he : Function.Even f) (n : ℕ) :
    iteratedDerivWithin n (descent f) (Ici 0) 0 =
      ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) • iteratedDeriv (2 * n) f 0 := by
  rw [iteratedDerivWithin_descent hf he n (show (0 : ℝ) ∈ Ici 0 from by simp)]
  simpa only [descent, Real.sqrt_zero] using radialIterate_at_zero n hf

/-! The local theorem uses an explicit cutoff extension. This extension is
constructed here; the input is not assumed to have a global even extension. -/

noncomputable def evenCutoff (r x : ℝ) : ℝ :=
  SmoothCutoffs.scaledCutoff (2 / r) x * SmoothCutoffs.scaledCutoff (2 / r) (-x)

noncomputable def localized (r : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  evenCutoff r x • f x

/--
@isnad1 id=contdiff.0h1v.s5.d96637c31dc3 from=translated src=- shape=0fc4d29f vocab=782e6d5a
-/
theorem contDiff_evenCutoff (r : ℝ) : ContDiff ℝ ∞ (evenCutoff r) :=
  (SmoothCutoffs.scaledCutoff_contDiff (2 / r)).mul
    ((SmoothCutoffs.scaledCutoff_contDiff (2 / r)).comp contDiff_id.neg)

/--
@isnad1 id=even.0h1v.s3.cb856a5f13b9 from=translated src=- shape=f736e2c1 vocab=2df7e840
-/
theorem even_evenCutoff (r : ℝ) : Function.Even (evenCutoff r) := by
  intro x
  simp only [evenCutoff, neg_neg, mul_comm]

/--
@isnad1 id=eventual.0h1v.s4.7931ccca1e5b from=translated src=- shape=988e3350 vocab=96d6c989
-/
theorem evenCutoff_eventually_one (r : ℝ) : evenCutoff r =ᶠ[𝓝 0] (fun _ => 1) := by
  have hn : (fun x => SmoothCutoffs.scaledCutoff (2 / r) (-x)) =ᶠ[𝓝 0] (fun _ => 1) :=
    (SmoothCutoffs.scaledCutoff_eventually_one_at_zero (2 / r)).comp_tendsto
      (by simpa using (continuous_neg.tendsto (0 : ℝ)))
  filter_upwards [SmoothCutoffs.scaledCutoff_eventually_one_at_zero (2 / r), hn]
    with x hx hn
  simp only [evenCutoff, hx, hn, mul_one]

omit [CompleteSpace E] in
/--
@isnad1 id=eventual.0h3v.s5.79e2fc96ac65 from=translated src=- shape=f838bac1 vocab=cf34f21d
-/
theorem localized_eventuallyEq (r : ℝ) (f : ℝ → E) : localized r f =ᶠ[𝓝 0] f := by
  filter_upwards [evenCutoff_eventually_one r] with x hx
  simp only [localized, hx, one_smul]

private theorem one_lt_scaled_abs {r x : ℝ} (hr : 0 < r) (hx : r ≤ |x|) :
    1 < |(2 / r) * x| := by
  rw [abs_mul, abs_of_pos (div_pos (by norm_num) hr)]
  calc
    (1 : ℝ) < 2 := by norm_num
    _ = (2 / r) * r := by field_simp
    _ ≤ (2 / r) * |x| := mul_le_mul_of_nonneg_left hx (div_pos (by norm_num) hr).le

omit [CompleteSpace E] in
/--
@isnad1 id=eventual.2h4v.s6.b96295a8de06 from=translated src=- shape=8c52b48b vocab=cdcb5d8f
-/
theorem localized_eventually_zero {r x : ℝ} (hr : 0 < r) (hx : r ≤ |x|) (f : ℝ → E) :
    localized r f =ᶠ[𝓝 x] (fun _ => 0) := by
  filter_upwards [SmoothCutoffs.scaledCutoff_eventually_zero (one_lt_scaled_abs hr hx)]
    with y hy
  simp only [localized, evenCutoff, hy, zero_mul, zero_smul]

omit [CompleteSpace E] in
/--
@isnad1 id=contdiff.2h3v.s6.0c1df58c180a from=translated src=- shape=6149a672 vocab=4b999af8
-/
theorem contDiff_localized {r : ℝ} (hr : 0 < r) {f : ℝ → E}
    (hf : ContDiffOn ℝ ∞ f (Ioo (-r) r)) : ContDiff ℝ ∞ (localized r f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : |x| < r
  · exact (contDiff_evenCutoff r).contDiffAt.smul
      (hf.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.mp hx)))
  · exact contDiffAt_const.congr_of_eventuallyEq
      (localized_eventually_zero hr (le_of_not_gt hx) f)

omit [CompleteSpace E] in
/--
@isnad1 id=even.2h3v.s6.613c83da6ede from=translated src=- shape=e7c37f7c vocab=8227c62c
-/
theorem even_localized {r : ℝ} (hr : 0 < r) {f : ℝ → E}
    (he : ∀ x ∈ Ioo (-r) r, f (-x) = f x) : Function.Even (localized r f) := by
  intro x
  by_cases hx : |x| < r
  · change evenCutoff r (-x) • f (-x) = evenCutoff r x • f x
    rw [even_evenCutoff r x, he x (abs_lt.mp hx)]
  · have hx' : r ≤ |x| := le_of_not_gt hx
    have hnx : r ≤ |-x| := by simpa only [abs_neg] using hx'
    rw [(localized_eventually_zero hr hnx f).eq_of_nhds,
      (localized_eventually_zero hr hx' f).eq_of_nhds]

omit [CompleteSpace E] in
/--
@isnad1 id=eventual.0h3v.s5.005481514d85 from=translated src=- shape=baede36c vocab=a5ac0dc7
-/
theorem descent_localized_eventuallyEq (r : ℝ) (f : ℝ → E) :
    descent (localized r f) =ᶠ[𝓝 0] descent f :=
  (localized_eventuallyEq r f).comp_tendsto
    (by simpa only [Real.sqrt_zero] using Real.continuous_sqrt.tendsto (0 : ℝ))

/-- Smoothness at the boundary requires only a smooth even germ on a symmetric
open interval. The global cutoff extension is constructed in the proof.
@isnad1 id=contdiff.3h3v.s7.6a42d06d0ba7 from=translated src=- shape=ade296a6 vocab=29a42391
-/
theorem contDiffWithinAt_descent_zero {r : ℝ} (hr : 0 < r) {f : ℝ → E}
    (hf : ContDiffOn ℝ ∞ f (Ioo (-r) r))
    (he : ∀ x ∈ Ioo (-r) r, f (-x) = f x) :
    ContDiffWithinAt ℝ ∞ (descent f) (Ici 0) 0 := by
  have hg := contDiffOn_descent (contDiff_localized hr hf) (even_localized hr he)
  have hEq := descent_localized_eventuallyEq r f
  exact (hg 0 (by simp)).congr_of_eventuallyEq
    (hEq.symm.filter_mono nhdsWithin_le_nhds) hEq.eq_of_nhds.symm

/--
@isnad1 id=contdiff.3h3v.s7.cf3c4f43e790 from=translated src=- shape=380872f3 vocab=5cf50bb4
-/
theorem contDiffOn_descent_local {r : ℝ} (hr : 0 < r) {f : ℝ → E}
    (hf : ContDiffOn ℝ ∞ f (Ioo (-r) r))
    (he : ∀ x ∈ Ioo (-r) r, f (-x) = f x) :
    ContDiffOn ℝ ∞ (descent f) (Ico 0 (r ^ 2)) := by
  intro X hX
  by_cases hz : X = 0
  · subst X
    exact (contDiffWithinAt_descent_zero hr hf he).mono Ico_subset_Ici_self
  · have hpos : 0 < X := lt_of_le_of_ne hX.1 (Ne.symm hz)
    have hsqrt : Real.sqrt X ∈ Ioo (-r) r := by
      constructor
      · linarith [Real.sqrt_nonneg X]
      · nlinarith [Real.sq_sqrt hX.1, Real.sqrt_nonneg X, hX.2]
    exact ((hf.contDiffAt (isOpen_Ioo.mem_nhds hsqrt)).comp X
      (Real.contDiffAt_sqrt hz)).contDiffWithinAt

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
/--
@isnad1 id=eq.2h4v.s6.2db1d92efab7 from=translated src=- shape=2834e878 vocab=a71e08ff
-/
theorem descent_square_local {r : ℝ} {f : ℝ → E}
    (he : ∀ x ∈ Ioo (-r) r, f (-x) = f x) {x : ℝ} (hx : x ∈ Ioo (-r) r) :
    descent f (x ^ 2) = f x := by
  rw [descent, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, he x hx]

/-- The exact endpoint jets of the local descent, using actual within
derivatives on the closed positive half-line.
@isnad1 id=eq.3h4v.s8.cbd67a79715c from=translated src=- shape=36aad45f vocab=539631b8
-/
theorem iteratedDerivWithin_descent_zero_local {r : ℝ} (hr : 0 < r) {f : ℝ → E}
    (hf : ContDiffOn ℝ ∞ f (Ioo (-r) r))
    (he : ∀ x ∈ Ioo (-r) r, f (-x) = f x) (n : ℕ) :
    iteratedDerivWithin n (descent f) (Ici 0) 0 =
      ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) • iteratedDeriv (2 * n) f 0 := by
  have h := iteratedDerivWithin_descent_zero
    (contDiff_localized hr hf) (even_localized hr he) n
  have hEq := descent_localized_eventuallyEq r f
  have hd : iteratedDerivWithin n (descent (localized r f)) (Ici 0) 0 =
      iteratedDerivWithin n (descent f) (Ici 0) 0 := by
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [(hEq.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hEq.eq_of_nhds n]
  rw [hd, (localized_eventuallyEq r f).iteratedDeriv_eq (2 * n)] at h
  exact h

end NavierStokes.EvenSmoothDescent
