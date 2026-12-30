import Tengoku.NavierStokesEuler.NavierStokes.TransportPrimitive
import Tengoku.NavierStokesEuler.NavierStokes.SmoothFourierData
import Tengoku.NavierStokesEuler.NavierStokes.ParametricTorusInverse
import Tengoku.NavierStokesEuler.NavierStokes.ChartScales
import Tengoku.NavierStokesEuler.NavierStokes.Flatness
import Tengoku.Seed.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Exact radial aliases and Fourier suppression

The compactification defect is retained as an actual function. Its averaging
and integration-by-parts identities concern genuine Bochner integrals.
-/

noncomputable section

open Set Function Filter MeasureTheory
open scoped ContDiff Interval Topology BigOperators

namespace NavierStokes.FourierAlias

open TorusInverse

abbrev State := ℝ × Plane

section Averages

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Integer translation invariance of an actual function on the universal cover.-/
noncomputable def TorusPeriodic (f : Plane → F) : Prop :=
  ∀ Y : Plane, ∀ k : Frequency, f (Y + ((k.1 : ℝ), (k.2 : ℝ))) = f Y

/-- The actual normalized unit-square average.-/
noncomputable def torusMean (f : Plane → F) : F :=
  ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f (x, y)

noncomputable def sliceMean (f : State → F) (U : ℝ) : F := torusMean (fun Y => f (U, Y))

/-- The exact defect in `D Ic = f - cutoffAlias`.-/
noncomputable def cutoffAlias (χ : ℝ → ℝ) (M : ℝ) (v : Plane) (f : State → F) (z : State) : F :=
  deriv χ z.1 • TransportPrimitive.totalIntegral M v f z

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/--
@isnad1 id=periodic.1h3v.s4.acb5f7daf878 from=translated src=- shape=babe73e8 vocab=767b5379
-/
theorem torusPeriodic_first {f : Plane → F} (hp : TorusPeriodic f) (y : ℝ) :
    Periodic (fun x => f (x, y)) 1 := by
  intro x
  simpa using hp (x, y) (1, 0)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/--
@isnad1 id=periodic.1h3v.s4.34d3ae57e376 from=translated src=- shape=baea19a5 vocab=767b5379
-/
theorem torusPeriodic_second {f : Plane → F} (hp : TorusPeriodic f) (x : ℝ) :
    Periodic (fun y => f (x, y)) 1 := by
  intro y
  simpa using hp (x, y) (0, 1)

/--
@isnad1 id=eq.1h3v.s6.d097ead557ff from=translated src=- shape=1b9a49c0 vocab=21ba5e60
-/
theorem periodic_integral_translate {g : ℝ → F} (hg : Periodic g 1) (c : ℝ) :
    (∫ x in (0 : ℝ)..1, g (x + c)) = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_zero, add_comm] using hg.intervalIntegral_add_eq c 0

/-- Averaging is invariant under any real torus translation.
@isnad1 id=eq.1h3v.s5.c56034443402 from=translated src=- shape=1920313a vocab=bffcf4e7
-/
theorem torusMean_translate {f : Plane → F} (hp : TorusPeriodic f) (Y : Plane) :
    torusMean (fun Z => f (Z + Y)) = torusMean f := by
  have hx (y : ℝ) : (∫ x in (0 : ℝ)..1, f (x + Y.1, y + Y.2)) =
      ∫ x in (0 : ℝ)..1, f (x, y + Y.2) :=
    periodic_integral_translate (torusPeriodic_first hp (y + Y.2)) Y.1
  have hy : Periodic (fun y => ∫ x in (0 : ℝ)..1, f (x, y)) 1 := by
    intro y
    apply intervalIntegral.integral_congr
    intro x _
    exact torusPeriodic_second hp x y
  change (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f (x + Y.1, y + Y.2)) = _
  simp_rw [hx]
  exact periodic_integral_translate hy Y.2

/--
@isnad1 id=eq.0h3v.s7.c0269efa73f8 from=translated src=- shape=30acde13 vocab=0df8d1bc
-/
theorem torusMean_smul (c : ℝ) (f : Plane → F) :
    torusMean (fun Y => c • f Y) = c • torusMean f := by
  simp only [torusMean, intervalIntegral.integral_smul]

/-- Fubini on two compact real intervals.
@isnad1 id=eq.3h6v.s6.144654388b73 from=translated src=- shape=c1032e9d vocab=f28c7af2
-/
theorem intervalIntegral_comm {g : Plane → F} (hg : Continuous g)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ y in c..d, ∫ x in a..b, g (x, y)) = ∫ x in a..b, ∫ y in c..d, g (x, y) := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  apply (integral_integral_swap ?_).symm
  change Integrable g ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))
  rw [Measure.prod_restrict]
  exact (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/--
@isnad1 id=continuo.2h5v.s6.f402d118cc3d from=translated src=- shape=39ac769b vocab=18ce7504
-/
theorem continuous_parameter_interval {H : Type} [TopologicalSpace H]
    [FirstCountableTopology H] [LocallyCompactSpace H] {g : H × ℝ → F}
    (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) :
    Continuous (fun x => ∫ u in a..b, g (x, u)) := by
  have heq : (fun x => ∫ u in a..b, g (x, u)) =
      (fun x => ∫ u in Icc a b, g (x, u)) := by
    funext x
    rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  rw [heq]
  exact continuous_parametric_integral_of_continuous (f := fun x u => g (x, u)) hg isCompact_Icc

/--
@isnad1 id=eq.0h2v.s5.2ab3a42bbdea from=translated src=- shape=1ecee7dc vocab=f4009112
-/
theorem torusMean_const [CompleteSpace F] (c : F) : torusMean (fun _ => c) = c := by
  simp [torusMean]

/--
@isnad1 id=eq.0h2v.s5.a09b03fc6da2 from=translated src=- shape=e44dc610 vocab=214f9eb9
-/
theorem torusMean_neg (f : Plane → F) : torusMean (fun Y => -f Y) = -torusMean f := by
  simp only [torusMean, intervalIntegral.integral_neg]

/--
@isnad1 id=eq.2h3v.s7.9c1fa8c13e03 from=translated src=- shape=f9393367 vocab=7fe89d36
-/
theorem torusMean_add {f g : Plane → F} (hf : Continuous f) (hg : Continuous g) :
    torusMean (fun Y => f Y + g Y) = torusMean f + torusMean g := by
  have hcf : Continuous (fun y => ∫ x in (0 : ℝ)..1, f (x, y)) :=
    continuous_parameter_interval (g := fun p : ℝ × ℝ => f (p.2, p.1))
      (hf.comp (continuous_snd.prodMk continuous_fst)) (by norm_num)
  have hcg : Continuous (fun y => ∫ x in (0 : ℝ)..1, g (x, y)) :=
    continuous_parameter_interval (g := fun p : ℝ × ℝ => g (p.2, p.1))
      (hg.comp (continuous_snd.prodMk continuous_fst)) (by norm_num)
  have hx (y : ℝ) : (∫ x in (0 : ℝ)..1, f (x, y) + g (x, y)) =
      (∫ x in (0 : ℝ)..1, f (x, y)) + ∫ x in (0 : ℝ)..1, g (x, y) :=
    intervalIntegral.integral_add
      ((hf.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      ((hg.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  unfold torusMean
  simp_rw [hx]
  exact intervalIntegral.integral_add (hcf.intervalIntegrable _ _) (hcg.intervalIntegrable _ _)

/--
@isnad1 id=eq.2h3v.s7.1f1c5ea0901f from=translated src=- shape=f9393367 vocab=db5973b7
-/
theorem torusMean_sub {f g : Plane → F} (hf : Continuous f) (hg : Continuous g) :
    torusMean (fun Y => f Y - g Y) = torusMean f - torusMean g := by
  simp only [sub_eq_add_neg]
  rw [torusMean_add hf hg.fun_neg, torusMean_neg]

/-- The torus and radial averages commute as actual iterated integrals.
@isnad1 id=eq.2h4v.s6.4a1bd3c621d9 from=translated src=- shape=3d156d43 vocab=c06b2eb9
-/
theorem torusMean_intervalIntegral {g : State → F} (hg : Continuous g)
    {a b : ℝ} (hab : a ≤ b) :
    torusMean (fun Y => ∫ s in a..b, g (s, Y)) = ∫ s in a..b, sliceMean g s := by
  have hx (y : ℝ) : (∫ x in (0 : ℝ)..1, ∫ s in a..b, g (s, (x, y))) =
      ∫ s in a..b, ∫ x in (0 : ℝ)..1, g (s, (x, y)) := by
    exact intervalIntegral_comm (g := fun p : Plane => g (p.1, (p.2, y)))
      (hg.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))) hab (by norm_num)
  have hc : Continuous (fun p : Plane => ∫ x in (0 : ℝ)..1, g (p.1, (x, p.2))) := by
    exact continuous_parameter_interval (g := fun p : Plane × ℝ => g (p.1.1, (p.2, p.1.2)))
      (hg.comp (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd)))
      (by norm_num : (0 : ℝ) ≤ 1)
  change (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, ∫ s in a..b, g (s, (x, y))) = _
  simp_rw [hx]
  exact intervalIntegral_comm hc hab (by norm_num)

/-- The shifted total integral has exactly the radially integrated source mean.
@isnad1 id=eq.4h7v.s7.0a04034bcdee from=translated src=- shape=7aebac80 vocab=0157711a
-/
theorem torusMean_totalIntegral {a b M : ℝ} {v : Plane} {f : State → F}
    (hab : a ≤ b) (hf : Continuous f) (hp : ∀ U, TorusPeriodic (fun Y => f (U, Y)))
    (hs : RadialAlias.RadiallySupported a b f) (U : ℝ) :
    sliceMean (TransportPrimitive.totalIntegral M v f) U = ∫ s in a..b, sliceMean f s := by
  have heq : (fun Y => TransportPrimitive.totalIntegral M v f (U, Y)) =
      (fun Y => ∫ s in a..b, f (s, Y + (M * (s - U)) • v)) := by
    funext Y
    exact TransportPrimitive.totalIntegral_eq_radialInterval hf hs (U, Y)
  have hc : Continuous (fun z : State => f (z.1, z.2 + (M * (z.1 - U)) • v)) := by
    exact hf.comp (continuous_fst.prodMk
      (continuous_snd.add ((continuous_const.mul (continuous_fst.sub continuous_const)).smul
        continuous_const)))
  change torusMean (fun Y => TransportPrimitive.totalIntegral M v f (U, Y)) = _
  rw [heq, torusMean_intervalIntegral hc hab]
  apply intervalIntegral.integral_congr
  intro s _
  exact torusMean_translate (hp s) ((M * (s - U)) • v)

/--
@isnad1 id=torusper.1h5v.s6.596f897b078e from=translated src=- shape=be3666a4 vocab=3d97e494
-/
theorem totalIntegral_periodic {M : ℝ} {v : Plane} {f : State → F}
    (hp : ∀ U, TorusPeriodic (fun Y => f (U, Y))) :
    ∀ U, TorusPeriodic (fun Y => TransportPrimitive.totalIntegral M v f (U, Y)) := by
  intro U Y k
  apply integral_congr_ae
  filter_upwards [] with u
  change f (U + u, (Y + ((k.1 : ℝ), (k.2 : ℝ))) + (M * u) • v) =
    f (U + u, Y + (M * u) • v)
  rw [add_right_comm Y ((k.1 : ℝ), (k.2 : ℝ))]
  exact hp (U + u) (Y + (M * u) • v) k

/--
@isnad1 id=torusper.1h6v.s5.4c0d34d65804 from=translated src=- shape=ea9b2ecf vocab=045cca95
-/
theorem cutoffAlias_periodic {χ : ℝ → ℝ} {M : ℝ} {v : Plane} {f : State → F}
    (hp : ∀ U, TorusPeriodic (fun Y => f (U, Y))) :
    ∀ U, TorusPeriodic (fun Y => cutoffAlias χ M v f (U, Y)) := by
  intro U Y k
  exact congrArg (fun q => deriv χ U • q) (totalIntegral_periodic hp U Y k)

/-- The exact defect is supported in the transition interval of the cutoff,
which may be strictly inside the radial support interval of the source.
@isnad1 id=radially.2h7v.s6.8093470129db from=translated src=- shape=d62b6671 vocab=dfa7cbc7
-/
theorem cutoffAlias_supported_on_transition {c d M : ℝ} {v : Plane} {f : State → F}
    {χ : ℝ → ℝ} (hleft : ∀ u ≤ c, χ u = 0) (hright : ∀ u, d ≤ u → χ u = 1) :
    RadialAlias.RadiallySupported c d (cutoffAlias χ M v f) := by
  intro z hz
  have hl : c ≤ z.1 := by
    by_contra hn
    have heq : χ =ᶠ[𝓝 z.1] (fun _ => 0) :=
      (eventually_lt_nhds (lt_of_not_ge hn)).mono (fun u hu => hleft u hu.le)
    have hd : deriv χ z.1 = 0 := by simpa using heq.deriv_eq
    exact hz (by simp only [cutoffAlias, hd, zero_smul])
  have hr : z.1 ≤ d := by
    by_contra hn
    have heq : χ =ᶠ[𝓝 z.1] (fun _ => 1) :=
      (eventually_gt_nhds (lt_of_not_ge hn)).mono (fun u hu => hright u hu.le)
    have hd : deriv χ z.1 = 0 := by simpa using heq.deriv_eq
    exact hz (by simp only [cutoffAlias, hd, zero_smul])
  exact ⟨hl, hr⟩

/--
@isnad1 id=eq.5h8v.s7.23d6f33f0d0f from=translated src=- shape=23871f21 vocab=24a0c62f
-/
theorem cutoffAlias_zero_mean_of_integratedMean_zero {a b M : ℝ} {v : Plane}
    {f : State → F} (χ : ℝ → ℝ) (hab : a ≤ b) (hf : Continuous f)
    (hp : ∀ U, TorusPeriodic (fun Y => f (U, Y)))
    (hs : RadialAlias.RadiallySupported a b f)
    (hm : (∫ s in a..b, sliceMean f s) = 0) (U : ℝ) :
    sliceMean (cutoffAlias χ M v f) U = 0 := by
  change torusMean (fun Y => deriv χ U • TransportPrimitive.totalIntegral M v f (U, Y)) = 0
  rw [torusMean_smul]
  change deriv χ U • sliceMean (TransportPrimitive.totalIntegral M v f) U = 0
  rw [torusMean_totalIntegral hab hf hp hs, hm, smul_zero]

/--
@isnad1 id=eq.5h8v.s7.0812a0cd6487 from=translated src=- shape=a996eb35 vocab=aef55331
-/
theorem cutoffAlias_zero_mean {a b M : ℝ} {v : Plane} {f : State → F}
    (χ : ℝ → ℝ) (hab : a ≤ b) (hf : Continuous f)
    (hp : ∀ U, TorusPeriodic (fun Y => f (U, Y)))
    (hs : RadialAlias.RadiallySupported a b f) (hm : ∀ U, sliceMean f U = 0) (U : ℝ) :
    sliceMean (cutoffAlias χ M v f) U = 0 := by
  apply cutoffAlias_zero_mean_of_integratedMean_zero χ hab hf hp hs _ U
  simp only [hm, intervalIntegral.integral_zero]

/--
@isnad1 id=torusper.1h4v.s8.bb8a50bb985e from=translated src=- shape=7de70495 vocab=b9befdc7
-/
theorem iteratedFDeriv_periodic {f : State → F}
    (hp : ∀ U, TorusPeriodic (fun Y => f (U, Y))) (n : ℕ) :
    ∀ U, TorusPeriodic (fun Y => iteratedFDeriv ℝ n f (U, Y)) := by
  intro U Y k
  have heq : (fun z : State => f (z + (0, ((k.1 : ℝ), (k.2 : ℝ))))) = f := by
    funext z
    change f (z.1 + 0, z.2 + ((k.1 : ℝ), (k.2 : ℝ))) = f z
    simpa only [add_zero] using hp z.1 z.2 k
  have h := congrArg (fun g : State → F => iteratedFDeriv ℝ n g (U, Y)) heq
  rw [iteratedFDeriv_comp_add_right] at h
  simpa only [Prod.mk_add_mk, add_zero] using h

/-- Actual smooth periodic fields have bounded finite prefixes of full Fréchet
jets on every compact radial slab.
@isnad1 id=ex.2h5v.s9.a288e89f8414 from=translated src=- shape=c47c95c2 vocab=25a24884
-/
theorem periodic_finiteJet_bound {f : State → F} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ U, TorusPeriodic (fun Y => f (U, Y))) (a b : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ U ∈ Icc a b, ∀ Y : Plane,
      ‖iteratedFDeriv ℝ j f (U, Y)‖ ≤ C := by
  let K : Set State := Icc a b ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hc : Continuous (fun z : State => ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j f z‖) :=
    continuous_finsetSum _ (fun j _ => (TransportPrimitive.iteratedFDeriv_contDiff hf j).continuous.norm)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro j hj U hU Y
  let k : Frequency := (-⌊Y.1⌋, -⌊Y.2⌋)
  let Z : Plane := Y + ((k.1 : ℝ), (k.2 : ℝ))
  have hZ : Z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    constructor
    · simpa only [Z, k, Prod.fst_add, Prod.fst, Int.cast_neg, ← sub_eq_add_neg, Int.fract]
        using (show Int.fract Y.1 ∈ Icc (0 : ℝ) 1 from
          ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
    · simpa only [Z, k, Prod.snd_add, Prod.snd, Int.cast_neg, ← sub_eq_add_neg, Int.fract]
        using (show Int.fract Y.2 ∈ Icc (0 : ℝ) 1 from
          ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have hperiod : iteratedFDeriv ℝ j f (U, Z) = iteratedFDeriv ℝ j f (U, Y) :=
    iteratedFDeriv_periodic hp j U Y k
  rw [← hperiod]
  have hj' : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  calc
    _ ≤ ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i f (U, Z)‖ :=
      Finset.single_le_sum (fun i _ => norm_nonneg _) hj'
    _ ≤ ‖∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i f (U, Z)‖‖ := Real.le_norm_self _
    _ ≤ C := hC (U, Z) ⟨hU, hZ⟩
    _ ≤ max C 0 := le_max_left _ _

variable [CompleteSpace F]

end Averages

section IntegrationByParts

/--
@isnad1 id=contdiff.2h3v.s8.caf6d64b27a3 from=translated src=- shape=c49aa124 vocab=53e79707
-/
theorem sourceJet_smooth (J : (State → ℂ) → State → ℂ) (f : State → ℂ) (p : ℕ)
    (hf : ContDiff ℝ ∞ f)
    (hJ : ∀ n < p, ContDiff ℝ ∞ (J (RadialAlias.sourceJet J f n))) :
    ContDiff ℝ ∞ (RadialAlias.sourceJet J f p) := by
  cases p with
  | zero => exact hf
  | succ p =>
    rw [RadialAlias.sourceJet_succ]
    exact TransportPrimitive.fixedDeriv_contDiff (hJ p (Nat.lt_succ_self p)) (1, 0)

/-- The existing repeated IBP identity, now for the actual U-dependent total
integral. No alias is discarded.
@isnad1 id=eq.6h8v.s9.c67c1c073cf7 from=translated src=- shape=f393ec6b vocab=bb2c71d3
-/
theorem totalIntegral_sourceJet {a b M : ℝ} {v : Plane}
    (J : (State → ℂ) → State → ℂ) (f : State → ℂ) (p : ℕ) (hM : M ≠ 0)
    (hf : ContDiff ℝ ∞ f) (hsf : RadialAlias.RadiallySupported a b f)
    (hJ : ∀ n < p, ContDiff ℝ ∞ (J (RadialAlias.sourceJet J f n)))
    (hsJ : ∀ n < p, RadialAlias.RadiallySupported a b (J (RadialAlias.sourceJet J f n)))
    (hr : ∀ n < p, RadialAlias.directionalDeriv v (J (RadialAlias.sourceJet J f n)) =
      RadialAlias.sourceJet J f n) (z : State) :
    TransportPrimitive.totalIntegral M v f z = (-M⁻¹) ^ p •
      TransportPrimitive.totalIntegral M v (RadialAlias.sourceJet J f p) z := by
  rw [TransportPrimitive.totalIntegral_eq_wholeAlias hf.continuous hsf,
    TransportPrimitive.totalIntegral_eq_wholeAlias (sourceJet_smooth J f p hf hJ).continuous
      (RadialAlias.sourceJet_radiallySupported J f p hsf hsJ)]
  exact RadialAlias.wholeAlias_sourceJet J f p hM
    (fun n hn => (hJ n hn).of_le (by simp)) hsJ hr

/--
@isnad1 id=eq.6h9v.s9.a63128ad8c76 from=translated src=- shape=065b9fd8 vocab=5c8b82b7
-/
theorem cutoffAlias_sourceJet {a b M : ℝ} {v : Plane}
    (χ : ℝ → ℝ) (J : (State → ℂ) → State → ℂ) (f : State → ℂ) (p : ℕ) (hM : M ≠ 0)
    (hf : ContDiff ℝ ∞ f) (hsf : RadialAlias.RadiallySupported a b f)
    (hJ : ∀ n < p, ContDiff ℝ ∞ (J (RadialAlias.sourceJet J f n)))
    (hsJ : ∀ n < p, RadialAlias.RadiallySupported a b (J (RadialAlias.sourceJet J f n)))
    (hr : ∀ n < p, RadialAlias.directionalDeriv v (J (RadialAlias.sourceJet J f n)) =
      RadialAlias.sourceJet J f n) (z : State) :
    cutoffAlias χ M v f z = (-M⁻¹) ^ p • cutoffAlias χ M v (RadialAlias.sourceJet J f p) z := by
  rw [cutoffAlias, totalIntegral_sourceJet J f p hM hf hsf hJ hsJ hr]
  exact smul_comm _ _ _

end IntegrationByParts

section ActualFourierInverse

open ParametricTorusInverse

/-- Remove the actual full torus mean at each fixed radial coordinate.-/
noncomputable def nonbarPart (f : State → ℂ) (z : State) : ℂ := f z - mean f z.1

/--
@isnad1 id=periodic.1h1v.s3.5ebdddfe3ccb from=translated src=- shape=b6154235 vocab=6c76bc75
-/
theorem nonbarPart_periodic {f : State → ℂ} (hp : ParametricTorusInverse.Periodic f) :
    ParametricTorusInverse.Periodic (nonbarPart f) := by
  intro U Y k
  exact congrArg (fun q => q - mean f U) (hp U Y k)

/--
@isnad1 id=zeromean.1h1v.s6.ff882c2cd2fc from=translated src=- shape=68de2d71 vocab=74c10c3a
-/
theorem nonbarPart_zeroMean {f : State → ℂ} (hf : ContDiff ℝ ∞ f) :
    ZeroMean (nonbarPart f) := by
  intro U
  rw [mean_eq_integral]
  change torusMean (fun Y => f (U, Y) - mean f U) = 0
  rw [torusMean_sub (f := fun Y => f (U, Y)) (g := fun _ => mean f U)
    (hf.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const, torusMean_const]
  change sliceMean f U - mean f U = 0
  have heq : sliceMean f U = mean f U := (mean_eq_integral f U).symm
  rw [heq, sub_self]

/--
@isnad1 id=radially.1h3v.s4.45ede211922b from=translated src=- shape=71a58917 vocab=2089f09c
-/
theorem nonbarPart_radiallySupported {a b : ℝ} {f : State → ℂ}
    (hs : RadialAlias.RadiallySupported a b f) :
    RadialAlias.RadiallySupported a b (nonbarPart f) := by
  intro z hz
  by_contra hn
  have hsource : ∀ Y : Plane, f (z.1, Y) = 0 := by
    intro Y
    by_contra hY
    exact hn (@hs (z.1, Y) hY)
  have hmean : mean f z.1 = 0 := by
    rw [mean_eq_integral]
    simp only [hsource, intervalIntegral.integral_zero]
  exact hz (by change f z - mean f z.1 = 0; rw [hmean, sub_zero]; exact hsource z.2)

end ActualFourierInverse

section SmallScale

/-- The actual chart slow scale is subpower relative to epsilon. Consequently
an arbitrary fixed slow loss can be absorbed into half of a positive epsilon
gain. The reciprocal-frequency premise alone would not imply this for an
unrestricted scale `S`.
@isnad1 id=eventual.3h5v.s7.29116eb441e7 from=translated src=- shape=305439b1 vocab=0ccea756
-/
theorem inverse_frequency_eventually_small {M : ℕ → ℝ} {h κ A growth : ℝ}
    (hh : 0 < h) (hκ : 0 < κ)
    (hbound : ∀ᶠ n in atTop, |M n|⁻¹ ≤
      A * ChartScales.epsilon h n ^ κ * ChartScales.S n ^ growth) :
    ∀ᶠ n in atTop, |M n|⁻¹ ≤ ChartScales.epsilon h n ^ (κ / 2) := by
  have ht : Tendsto (fun n : ℕ => A * (ChartScales.S n ^ growth *
      ChartScales.epsilon h n ^ (κ / 2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (ChartScales.slow_power_epsilon_tendsto_zero h hh growth (κ / 2) (half_pos hκ)).const_mul A
  have hs : ∀ᶠ n : ℕ in atTop, A * (ChartScales.S n ^ growth *
      ChartScales.epsilon h n ^ (κ / 2)) < 1 :=
    (tendsto_order.1 ht).2 1 zero_lt_one
  filter_upwards [hbound, hs] with n hn hsn
  have he : ChartScales.epsilon h n ^ κ =
      ChartScales.epsilon h n ^ (κ / 2) * ChartScales.epsilon h n ^ (κ / 2) := by
    rw [← Real.rpow_add (ChartScales.epsilon_pos h n)]
    congr 1
    ring
  calc
    _ ≤ A * ChartScales.epsilon h n ^ κ * ChartScales.S n ^ growth := hn
    _ = (A * (ChartScales.S n ^ growth * ChartScales.epsilon h n ^ (κ / 2))) *
        ChartScales.epsilon h n ^ (κ / 2) := by rw [he]; ring
    _ ≤ 1 * ChartScales.epsilon h n ^ (κ / 2) :=
      mul_le_mul_of_nonneg_right hsn.le (Real.rpow_nonneg (ChartScales.epsilon_pos h n).le _)
    _ = _ := one_mul _

/-- For each requested epsilon power one fixed finite IBP order suffices.
@isnad1 id=ex.3h6v.s7.d36bf8e1e240 from=translated src=- shape=4bcb080d vocab=8ec57d14
-/
theorem inverse_frequency_power_le_epsilon {M : ℕ → ℝ} {h κ A growth : ℝ}
    (hh : 0 < h) (hκ : 0 < κ)
    (hbound : ∀ᶠ n in atTop, |M n|⁻¹ ≤
      A * ChartScales.epsilon h n ^ κ * ChartScales.S n ^ growth) (N : ℕ) :
    ∃ p : ℕ, ∀ᶠ n in atTop, (|M n|⁻¹) ^ p ≤ ChartScales.epsilon h n ^ N := by
  obtain ⟨p, hp⟩ := exists_nat_gt ((N : ℝ) / (κ / 2))
  have hNp : (N : ℝ) ≤ (κ / 2) * (p : ℝ) := by
    have hp' := (div_lt_iff₀ (half_pos hκ)).mp hp
    nlinarith
  refine ⟨p, ?_⟩
  filter_upwards [inverse_frequency_eventually_small hh hκ hbound] with n hn
  calc
    _ ≤ (ChartScales.epsilon h n ^ (κ / 2)) ^ p :=
      pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) hn p
    _ = ChartScales.epsilon h n ^ ((κ / 2) * (p : ℝ)) :=
      (Real.rpow_mul_natCast (ChartScales.epsilon_pos h n).le _ p).symm
    _ ≤ ChartScales.epsilon h n ^ (N : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (ChartScales.epsilon_pos h n)
        (ChartScales.epsilon_le_one h hh.le n) hNp
    _ = ChartScales.epsilon h n ^ N := Real.rpow_natCast _ _

end SmallScale

end NavierStokes.FourierAlias
