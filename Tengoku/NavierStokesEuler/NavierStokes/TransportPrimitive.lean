import Tengoku.NavierStokesEuler.NavierStokes.RadialAlias
import Tengoku.Seed.Analysis.Calculus.ParametricIntervalIntegral
import Tengoku.Seed.Analysis.Calculus.FDeriv.Mul
import Tengoku.Seed.Analysis.Calculus.ContDiff.Bounds
import Tengoku.Seed.Analysis.SpecialFunctions.SmoothTransition
import Tengoku.Seed.Analysis.Normed.Group.Bounded

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Actual shifted transport primitives

The source is integrated along a fixed translation direction. All integrals are
Bochner integrals. Compact radial support is used to justify local fixed finite
integration intervals, so ordinary derivatives pass under the integral without
differentiating the translation parameter.
-/

noncomputable section

open Set Function MeasureTheory Filter
open scoped ContDiff Interval Topology

namespace NavierStokes.TransportPrimitive

universe u

section ParameterIntegral

variable {H G : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedSpace ℝ H] [NormedSpace ℝ G] in
/-- Continuity gives a uniform bound near a parameter value on a compact interval.
The parameter space need not be finite dimensional.
@isnad1 id=ex.1h6v.s6.7a1cfd01c1fd from=translated src=- shape=053ea792 vocab=44bf8de6
-/
theorem uniform_local_bound {g : H × ℝ → G} (hg : Continuous g) (x : H) (a b : ℝ) :
    ∃ ε > 0, ∃ C : ℝ, ∀ y ∈ Metric.ball x ε, ∀ u ∈ uIcc a b, ‖g (y, u)‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (hg.comp (continuous_const.prodMk continuous_id)).continuousOn
  let S : Set (H × ℝ) := {z | ‖g z‖ < C + 1}
  have hS : IsOpen S := isOpen_lt hg.norm continuous_const
  have hsub : ({x} : Set H) ×ˢ uIcc a b ⊆ S := by
    rintro ⟨y, u⟩ ⟨hy, hu⟩
    simp only [mem_singleton_iff] at hy
    subst y
    exact lt_of_le_of_lt (hC u hu) (lt_add_one C)
  obtain ⟨V, W, hV, _, hxV, hW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc hS hsub
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hxV (mem_singleton x)))
  exact ⟨ε, hε, C + 1, fun y hy u hu => (hVW ⟨hball hy, hW hu⟩).le⟩

/-- The parameter derivative of a jointly smooth integrand.-/
noncomputable def parameterDerivative (g : H × ℝ → G) (z : H × ℝ) : H →L[ℝ] G :=
  (fderiv ℝ g z).comp (ContinuousLinearMap.inl ℝ H ℝ)

/--
@isnad1 id=contdiff.1h3v.s7.5b2d16e7d406 from=translated src=- shape=2d96ed8d vocab=e3efd213
-/
theorem parameterDerivative_contDiff {g : H × ℝ → G} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (parameterDerivative g) := by
  exact (hg.fderiv_right (by simp)).clm_comp contDiff_const

end ParameterIntegral

section Shifted

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A fixed translation along the transport direction.-/
noncomputable def shift (M : ℝ) (v : E) (z : ℝ × E) (u : ℝ) : ℝ × E :=
  z + (u, (M * u) • v)

/-- The past half-line primitive, in fixed integration coordinates.-/
noncomputable def pastIntegral (M : ℝ) (v : E) (f : ℝ × E → F) (z : ℝ × E) : F :=
  ∫ u in Iic (0 : ℝ), f (shift M v z u)

/-- The complete translated radial integral.-/
noncomputable def totalIntegral (M : ℝ) (v : E) (f : ℝ × E → F) (z : ℝ × E) : F :=
  ∫ u : ℝ, f (shift M v z u)

/-- Compactification with a fixed radial cutoff.-/
noncomputable def compactIntegral (χ : ℝ → ℝ) (M : ℝ) (v : E)
    (f : ℝ × E → F) (z : ℝ × E) : F :=
  pastIntegral M v f z - χ z.1 • totalIntegral M v f z

/--
@isnad1 id=eq.0h5v.s5.fa43247637e5 from=translated src=- shape=1958012a vocab=4ce34760
-/
@[simp] theorem shift_fst (M : ℝ) (v : E) (z : ℝ × E) (u : ℝ) :
    (shift M v z u).1 = z.1 + u := rfl

/--
@isnad1 id=eq.0h5v.s7.3517d8a38a7e from=translated src=- shape=8bb03f58 vocab=a6474f46
-/
@[simp] theorem shift_snd (M : ℝ) (v : E) (z : ℝ × E) (u : ℝ) :
    (shift M v z u).2 = z.2 + (M * u) • v := rfl

/--
@isnad1 id=eq.0h4v.s5.3f279870813d from=translated src=- shape=cb22bcda vocab=e50b03c6
-/
@[simp] theorem shift_zero (M : ℝ) (v : E) (z : ℝ × E) : shift M v z 0 = z := by
  simp [shift]

/--
@isnad1 id=contdiff.0h3v.s7.83507494ad68 from=translated src=- shape=a51cd7c4 vocab=b38a53e8
-/
theorem shift_contDiff (M : ℝ) (v : E) :
    ContDiff ℝ ∞ (fun p : (ℝ × E) × ℝ => shift M v p.1 p.2) := by
  dsimp only [shift]
  exact contDiff_fst.add (contDiff_snd.prodMk
    ((contDiff_const.mul contDiff_snd).smul contDiff_const))

omit [NormedSpace ℝ F] in
/--
@isnad1 id=continuo.1h6v.s6.1bcd573f296f from=translated src=- shape=6748b35c vocab=6d23e174
-/
theorem shifted_continuous {f : ℝ × E → F} (hf : Continuous f)
    (M : ℝ) (v : E) (z : ℝ × E) : Continuous (fun u => f (shift M v z u)) := by
  exact hf.comp ((shift_contDiff M v).continuous.comp (continuous_const.prodMk continuous_id))

omit [NormedSpace ℝ F] in
/--
@isnad1 id=le.1h8v.s6.744adb053e45 from=translated src=- shape=d876f79c vocab=78969fe9
-/
theorem shifted_support_subset {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) :
    support (fun u => f (shift M v z u)) ⊆ Icc (a - z.1) (b - z.1) := by
  intro u hu
  have h := hs hu
  change a ≤ z.1 + u ∧ z.1 + u ≤ b at h
  constructor <;> linarith [h.1, h.2]

omit [NormedSpace ℝ F] in
/--
@isnad1 id=integrab.2h8v.s6.e5d96e0b4cb1 from=translated src=- shape=49a329ee vocab=c4488d67
-/
theorem shifted_integrable {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) :
    Integrable (fun u => f (shift M v z u)) := by
  exact (shifted_continuous hf M v z).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (shifted_support_subset hs z))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
/--
@isnad1 id=eq.2h6v.s5.852c1a899472 from=translated src=- shape=0bd4b898 vocab=0982e130
-/
theorem radial_zero_of_lt {a b : ℝ} {f : ℝ × E → F}
    (hs : RadialAlias.RadiallySupported a b f) {z : ℝ × E} (hz : z.1 < a) : f z = 0 := by
  by_contra hn
  exact (not_le_of_gt hz) (hs hn).1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
/--
@isnad1 id=eq.2h6v.s5.51d1da075b4a from=translated src=- shape=cee9f27e vocab=0982e130
-/
theorem radial_zero_of_gt {a b : ℝ} {f : ℝ × E → F}
    (hs : RadialAlias.RadiallySupported a b f) {z : ℝ × E} (hz : b < z.1) : f z = 0 := by
  by_contra hn
  exact (not_le_of_gt hz) (hs hn).2

/-- The past integral is locally a finite interval integral with fixed endpoints.
@isnad1 id=eq.3h9v.s7.df060f8ba9b9 from=translated src=- shape=593c973a vocab=acc79357
-/
theorem pastIntegral_eq_interval {a b M c : ℝ} {v : E} {f : ℝ × E → F}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f)
    (z : ℝ × E) (hc : z.1 + c < a) :
    pastIntegral M v f z = ∫ u in c..0, f (shift M v z u) := by
  have hi := shifted_integrable (M := M) (v := v) hf hs z
  have hz : (∫ u in Iic c, f (shift M v z u)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun u hu =>
      radial_zero_of_lt hs (by change u ≤ c at hu; simp only [shift_fst]; linarith)
  simpa only [hz, sub_zero, pastIntegral] using
    intervalIntegral.integral_Iic_sub_Iic (hi.integrableOn (s := Iic c))
      (hi.integrableOn (s := Iic 0))

/--
@isnad1 id=eq.3h10v.s6.f4825330fb2f from=translated src=- shape=5125165d vocab=68578ed9
-/
theorem totalIntegral_eq_interval {a b M c d : ℝ} {v : E} {f : ℝ × E → F}
    (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E)
    (hc : z.1 + c < a) (hd : b ≤ z.1 + d) :
    totalIntegral M v f z = ∫ u in c..d, f (shift M v z u) := by
  symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro u hu
  have h := hs hu
  change a ≤ z.1 + u ∧ z.1 + u ≤ b at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/--
@isnad1 id=eventual.2h8v.s7.c9d7ee6cd04e from=translated src=- shape=88505f16 vocab=40068043
-/
theorem pastIntegral_eventually_eq_interval {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) :
    pastIntegral M v f =ᶠ[𝓝 z]
      (fun y => ∫ u in (a - z.1 - 1)..0, f (shift M v y u)) := by
  have hn : {y : ℝ × E | y.1 < z.1 + 1} ∈ 𝓝 z :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds (by dsimp; linarith)
  filter_upwards [hn] with y hy
  exact pastIntegral_eq_interval hf hs y (by change y.1 < z.1 + 1 at hy; linarith)

/-- All actual Fréchet derivatives retain radial support.
@isnad1 id=radially.1h5v.s8.f9cb84dbed4c from=translated src=- shape=aae77a0c vocab=70daefbc
-/
theorem radialSupport_fderiv {a b : ℝ} {f : ℝ × E → F}
    (hs : RadialAlias.RadiallySupported a b f) :
    RadialAlias.RadiallySupported a b (fderiv ℝ f) := by
  have hts : tsupport f ⊆ Prod.fst ⁻¹' Icc a b :=
    closure_minimal hs (isClosed_Icc.preimage continuous_fst)
  intro z hz
  by_contra hn
  exact hz (fderiv_of_notMem_tsupport ℝ (fun h => hn (hts h)))

/-- An ordinary derivative in any fixed direction, including a slow parameter.-/
noncomputable def fixedDeriv (w : ℝ × E) (f : ℝ × E → F) (z : ℝ × E) : F :=
  fderiv ℝ f z w

/--
@isnad1 id=contdiff.1h4v.s7.d7c091cd234b from=translated src=- shape=af56fde7 vocab=5a507b64
-/
theorem fixedDeriv_contDiff {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) (w : ℝ × E) :
    ContDiff ℝ ∞ (fixedDeriv w f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

/--
@isnad1 id=radially.1h6v.s5.7481e8285289 from=translated src=- shape=f228e2bc vocab=864c5ba7
-/
theorem fixedDeriv_supported {a b : ℝ} {f : ℝ × E → F}
    (hs : RadialAlias.RadiallySupported a b f) (w : ℝ × E) :
    RadialAlias.RadiallySupported a b (fixedDeriv w f) :=
  RadialAlias.radialSupport_fderiv_apply hs w

/--
@isnad1 id=hasderiv.0h5v.s7.4468d15e7dc5 from=translated src=- shape=d584ceed vocab=717ddce2
-/
theorem shift_hasDerivAt (M : ℝ) (v : E) (z : ℝ × E) (u : ℝ) :
    HasDerivAt (shift M v z) (1, M • v) u := by
  unfold shift
  have h := ((hasDerivAt_const u z.1).add (hasDerivAt_id u)).prodMk
    ((hasDerivAt_const u z.2).add (((hasDerivAt_id u).const_mul M).smul_const v))
  simpa only [id_eq, Pi.add_apply, shift, zero_add, mul_one, Prod.add_def] using h

/--
@isnad1 id=hasderiv.1h7v.s7.e0fc8040dc3a from=translated src=- shape=5d8de52a vocab=4ffae120
-/
theorem shifted_hasDerivAt {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f)
    (M : ℝ) (v : E) (z : ℝ × E) (u : ℝ) :
    HasDerivAt (fun t => f (shift M v z t))
      (fixedDeriv (1, M • v) f (shift M v z u)) u :=
  ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt u (shift_hasDerivAt M v z u)

/-- This derivative is exactly `∂U + M v·∂Y`.
@isnad1 id=eq.0h6v.s8.f365d9a59d32 from=translated src=- shape=bfdfcd52 vocab=f8cabd30
-/
theorem transport_eq_partials (M : ℝ) (v : E) (f : ℝ × E → F) (z : ℝ × E) :
    fixedDeriv (1, M • v) f z = fixedDeriv (1, 0) f z + M • fixedDeriv (0, v) f z := by
  have hv : ((1 : ℝ), M • v) = (1, (0 : E)) + M • ((0 : ℝ), v) := by
    ext <;> simp
  simp only [fixedDeriv, hv, map_add, map_smul]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/--
@isnad1 id=eq.3h6v.s6.00c35997ce6c from=translated src=- shape=61c560fe vocab=aaf47d9c
-/
theorem radial_zero_of_le {a b : ℝ} {f : ℝ × E → F}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f)
    {z : ℝ × E} (hz : z.1 ≤ a) : f z = 0 := by
  have hc : Continuous (fun u : ℝ => f (u, z.2)) :=
    hf.comp (continuous_id.prodMk continuous_const)
  have hsupport : support (fun u : ℝ => f (u, z.2)) ⊆ Ioo a b := by
    simpa only [interior_Icc] using hc.isOpen_support.subset_interior_iff.mpr
      (show support (fun u : ℝ => f (u, z.2)) ⊆ Icc a b from fun u hu => hs hu)
  by_contra hn
  exact (not_lt_of_ge hz) (hsupport hn).1

/--
@isnad1 id=eq.3h8v.s6.85641d1fb52f from=translated src=- shape=56a7526e vocab=365e8ec8
-/
theorem pastIntegral_eq_zero_of_le {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f)
    (z : ℝ × E) (hz : z.1 ≤ a) : pastIntegral M v f z = 0 := by
  exact setIntegral_eq_zero_of_forall_eq_zero fun u hu =>
    radial_zero_of_le hf hs (by change u ≤ 0 at hu; simp only [shift_fst]; linarith)

/--
@isnad1 id=eq.2h8v.s6.1ae3e7f2dfe1 from=translated src=- shape=48a26891 vocab=5e663606
-/
theorem pastIntegral_eq_total_of_ge {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hs : RadialAlias.RadiallySupported a b f)
    (z : ℝ × E) (hz : b ≤ z.1) : pastIntegral M v f z = totalIntegral M v f z := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  have hu' : 0 < u := not_le.mp hu
  exact radial_zero_of_gt hs (by simp only [shift_fst]; linarith)

/--
@isnad1 id=radially.4h8v.s7.dad1a34add16 from=translated src=- shape=5b973dd6 vocab=e47a3a63
-/
theorem compactIntegral_supported {a b M : ℝ} {v : E} {f : ℝ × E → F} {χ : ℝ → ℝ}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f)
    (hleft : ∀ u ≤ a, χ u = 0) (hright : ∀ u, b ≤ u → χ u = 1) :
    RadialAlias.RadiallySupported a b (compactIntegral χ M v f) := by
  intro z hz
  change compactIntegral χ M v f z ≠ 0 at hz
  constructor
  · by_contra hn
    have hza : z.1 ≤ a := le_of_not_ge hn
    exact hz (by simp [compactIntegral, pastIntegral_eq_zero_of_le hf hs z hza, hleft _ hza])
  · by_contra hn
    have hzb : b ≤ z.1 := le_of_not_ge hn
    exact hz (by simp [compactIntegral, pastIntegral_eq_total_of_ge hs z hzb, hright _ hzb])

/-- An explicit smooth transition with specified plateau thresholds.-/
noncomputable def cutoff (c d : ℝ) (u : ℝ) : ℝ :=
  Real.smoothTransition ((u - c) / (d - c))

/--
@isnad1 id=contdiff.0h2v.s5.13ff227530d8 from=translated src=- shape=7c676072 vocab=a81d7f83
-/
theorem cutoff_contDiff (c d : ℝ) : ContDiff ℝ ∞ (cutoff c d) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/--
@isnad1 id=eq.2h3v.s4.72e452dac14b from=translated src=- shape=430d385d vocab=121d76eb
-/
theorem cutoff_zero {c d u : ℝ} (hcd : c < d) (hu : u ≤ c) : cutoff c d u = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu)
    (sub_nonneg.mpr hcd.le))

/--
@isnad1 id=eq.2h3v.s4.36cd3df7b20b from=translated src=- shape=21795efa vocab=121d76eb
-/
theorem cutoff_one {c d u : ℝ} (hcd : c < d) (hu : d ≤ u) : cutoff c d u = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hcd)).mpr (by linarith))

/--
@isnad1 id=mem.0h3v.s4.ae5cba1001da from=translated src=- shape=cfae5998 vocab=7b15cf7e
-/
theorem cutoff_mem_Icc (c d u : ℝ) : cutoff c d u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The canonical cutoff has both plateaus strictly inside the support interval.-/
noncomputable def interiorCutoff (a b : ℝ) : ℝ → ℝ :=
  cutoff ((2 * a + b) / 3) ((a + 2 * b) / 3)

/--
@isnad1 id=contdiff.0h2v.s5.2232478359b3 from=translated src=- shape=7c676072 vocab=763dfc0b
-/
theorem interiorCutoff_contDiff (a b : ℝ) : ContDiff ℝ ∞ (interiorCutoff a b) :=
  cutoff_contDiff _ _

/--
@isnad1 id=eq.2h3v.s6.dce74b27fb4d from=translated src=- shape=e4b2c2f7 vocab=87193277
-/
theorem interiorCutoff_zero {a b u : ℝ} (hab : a < b) (hu : u ≤ (2 * a + b) / 3) :
    interiorCutoff a b u = 0 := cutoff_zero (by linarith) hu

/--
@isnad1 id=eq.2h3v.s6.1d15214c7943 from=translated src=- shape=b0eb116b vocab=87193277
-/
theorem interiorCutoff_one {a b u : ℝ} (hab : a < b) (hu : (a + 2 * b) / 3 ≤ u) :
    interiorCutoff a b u = 1 := cutoff_one (by linarith) hu

/--
@isnad1 id=radially.3h7v.s6.780c1a3b3298 from=translated src=- shape=611e8350 vocab=ac55fec6
-/
theorem canonicalCompact_supported {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hab : a < b) (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f) :
    RadialAlias.RadiallySupported a b (compactIntegral (interiorCutoff a b) M v f) :=
  compactIntegral_supported hf hs
    (fun u hu => interiorCutoff_zero hab (by linarith))
    (fun u hu => interiorCutoff_one hab (by linarith))

/-- The complementary future integral used at the right support edge.-/
noncomputable def futureIntegral (M : ℝ) (v : E) (f : ℝ × E → F) (z : ℝ × E) : F :=
  ∫ u in Ioi (0 : ℝ), f (shift M v z u)

/--
@isnad1 id=eq.2h8v.s7.3585526f6069 from=translated src=- shape=feba0ab7 vocab=ea24a70f
-/
theorem past_add_future {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) :
    pastIntegral M v f z + futureIntegral M v f z = totalIntegral M v f z :=
  intervalIntegral.integral_Iic_add_Ioi (shifted_integrable hf hs z).integrableOn
    (shifted_integrable hf hs z).integrableOn

/--
@isnad1 id=eq.3h9v.s7.62523d9fba53 from=translated src=- shape=899d77d3 vocab=cf976d1d
-/
theorem compactIntegral_eq_neg_future {a b M : ℝ} {v : E}
    {f : ℝ × E → F} {χ : ℝ → ℝ} (hf : Continuous f)
    (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) (hχ : χ z.1 = 1) :
    compactIntegral χ M v f z = -futureIntegral M v f z := by
  rw [compactIntegral, hχ, one_smul, ← past_add_future hf hs]
  abel

/--
@isnad1 id=eq.2h8v.s7.a9ffc61aa2f8 from=translated src=- shape=69976727 vocab=7a94228a
-/
theorem pastIntegral_eq_supportInterval {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) :
    pastIntegral M v f z = ∫ u in (a - z.1)..0, f (shift M v z u) := by
  have hi := shifted_integrable (M := M) (v := v) hf hs z
  have hz : (∫ u in Iic (a - z.1), f (shift M v z u)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun u hu =>
      radial_zero_of_le hf hs
        (by change u ≤ a - z.1 at hu; simp only [shift_fst]; linarith)
  simpa only [hz, sub_zero, pastIntegral] using
    intervalIntegral.integral_Iic_sub_Iic (hi.integrableOn (s := Iic (a - z.1)))
      (hi.integrableOn (s := Iic 0))

/--
@isnad1 id=eq.2h8v.s7.b27692ce4101 from=translated src=- shape=761bcdcb vocab=460f5fb3
-/
theorem totalIntegral_eq_supportInterval {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) :
    totalIntegral M v f z = ∫ u in (a - z.1)..(b - z.1), f (shift M v z u) := by
  symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  have ho : support (fun u => f (shift M v z u)) ⊆ Ioo (a - z.1) (b - z.1) := by
    simpa only [interior_Icc] using
      (shifted_continuous hf M v z).isOpen_support.subset_interior_iff.mpr
        (shifted_support_subset hs z)
  exact ho.trans Ioo_subset_Ioc_self

/-- The alternative radial-coordinate formula is derived by translation.
@isnad1 id=eq.2h8v.s7.d98dfb5b01cc from=translated src=- shape=1781a9ca vocab=40ae8074
-/
theorem pastIntegral_eq_radialInterval {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) :
    pastIntegral M v f z = ∫ s in a..z.1, f (s, z.2 + (M * (s - z.1)) • v) := by
  rw [pastIntegral_eq_supportInterval hf hs]
  have heq : (fun u => f (shift M v z u)) =
      (fun u => f (u + z.1, z.2 + (M * ((u + z.1) - z.1)) • v)) := by
    funext u
    congr 1
    ext <;> simp [shift, add_comm]
  rw [heq]
  simpa only [sub_add_cancel, zero_add] using
    (intervalIntegral.integral_comp_add_right
      (fun s => f (s, z.2 + (M * (s - z.1)) • v)) z.1 (a := a - z.1) (b := 0))

/--
@isnad1 id=eq.2h8v.s7.a90c297a7a23 from=translated src=- shape=b4cb1cb8 vocab=7c8a99f6
-/
theorem totalIntegral_eq_radialInterval {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) :
    totalIntegral M v f z = ∫ s in a..b, f (s, z.2 + (M * (s - z.1)) • v) := by
  rw [totalIntegral_eq_supportInterval hf hs]
  have heq : (fun u => f (shift M v z u)) =
      (fun u => f (u + z.1, z.2 + (M * ((u + z.1) - z.1)) • v)) := by
    funext u
    congr 1
    ext <;> simp [shift, add_comm]
  rw [heq]
  simpa only [sub_add_cancel] using
    (intervalIntegral.integral_comp_add_right
      (fun s => f (s, z.2 + (M * (s - z.1)) • v)) z.1 (a := a - z.1) (b := b - z.1))

/--
@isnad1 id=eq.2h8v.s7.433c7c3a8541 from=translated src=- shape=ba17e7dc vocab=d01b8882
-/
theorem futureIntegral_eq_radialInterval {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) :
    futureIntegral M v f z = ∫ s in z.1..b, f (s, z.2 + (M * (s - z.1)) • v) := by
  have hc : Continuous (fun s : ℝ => f (s, z.2 + (M * (s - z.1)) • v)) := by
    exact hf.comp (continuous_id.prodMk
      (continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).smul
        continuous_const)))
  have h := past_add_future (M := M) (v := v) hf hs z
  rw [pastIntegral_eq_radialInterval hf hs, totalIntegral_eq_radialInterval hf hs] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a z.1)
    (hc.intervalIntegrable z.1 b)] at h
  exact add_left_cancel h

/--
@isnad1 id=le.4h9v.s7.d492b7226891 from=translated src=- shape=4e3602f2 vocab=2efdcf92
-/
theorem totalIntegral_norm_le {a b M C : ℝ} {v : E} {f : ℝ × E → F}
    (hab : a ≤ b) (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f)
    (hbound : ∀ s ∈ Icc a b, ∀ Y : E, ‖f (s, Y)‖ ≤ C) (z : ℝ × E) :
    ‖totalIntegral M v f z‖ ≤ C * (b - a) := by
  rw [totalIntegral_eq_radialInterval hf hs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := C)
    (f := fun s => f (s, z.2 + (M * (s - z.1)) • v)) (a := a) (b := b)
    (fun s hs => hbound s (by simpa only [uIcc_of_le hab] using uIoc_subset_uIcc hs) _)
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using h

/-- Only the radial support length enters; there is no power of M in this bound.
@isnad1 id=le.4h9v.s7.360314f5f9d1 from=translated src=- shape=4e3602f2 vocab=d3b604c0
-/
theorem pastIntegral_norm_le {a b M C : ℝ} {v : E} {f : ℝ × E → F}
    (hab : a ≤ b) (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f)
    (hbound : ∀ s ∈ Icc a b, ∀ Y : E, ‖f (s, Y)‖ ≤ C) (z : ℝ × E) :
    ‖pastIntegral M v f z‖ ≤ C * (b - a) := by
  have hnorm : RadialAlias.RadiallySupported a b (fun x => ‖f x‖) := by
    intro x hx
    exact hs (norm_ne_zero_iff.mp hx)
  calc
    ‖pastIntegral M v f z‖ ≤ ∫ u in Iic (0 : ℝ), ‖f (shift M v z u)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, ‖f (shift M v z u)‖ :=
      setIntegral_le_integral (shifted_integrable hf hs z).norm
        (Eventually.of_forall fun _ => norm_nonneg _)
    _ ≤ ‖totalIntegral M v (fun x => ‖f x‖) z‖ := Real.le_norm_self _
    _ ≤ C * (b - a) := totalIntegral_norm_le (f := fun x => ‖f x‖) hab hf.norm hnorm
      (fun s hs Y => by simpa only [norm_norm] using hbound s hs Y) z

/--
@isnad1 id=le.6h11v.s7.184fe1a542fa from=translated src=- shape=5a585665 vocab=ff89b231
-/
theorem compactIntegral_norm_le {a b M C K : ℝ} {v : E} {f : ℝ × E → F} {χ : ℝ → ℝ}
    (hab : a ≤ b) (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f)
    (hbound : ∀ s ∈ Icc a b, ∀ Y : E, ‖f (s, Y)‖ ≤ C)
    (hK : 0 ≤ K) (hχ : ∀ u, |χ u| ≤ K) (z : ℝ × E) :
    ‖compactIntegral χ M v f z‖ ≤ (1 + K) * C * (b - a) := by
  have hC : 0 ≤ C := (norm_nonneg (f (a, 0))).trans (hbound a ⟨le_rfl, hab⟩ 0)
  calc
    ‖compactIntegral χ M v f z‖ ≤ ‖pastIntegral M v f z‖ +
        |χ z.1| * ‖totalIntegral M v f z‖ := by
      simpa only [compactIntegral, norm_smul, Real.norm_eq_abs] using
        norm_sub_le (pastIntegral M v f z) (χ z.1 • totalIntegral M v f z)
    _ ≤ C * (b - a) + K * (C * (b - a)) := by
      exact add_le_add (pastIntegral_norm_le hab hf hs hbound z)
        (mul_le_mul (hχ _) (totalIntegral_norm_le hab hf hs hbound z) (norm_nonneg _) hK)
    _ = (1 + K) * C * (b - a) := by ring

/--
@isnad1 id=eq.4h9v.s7.443b97a7ce16 from=translated src=- shape=e19dc2ec vocab=d0f77c43
-/
theorem pastIntegral_add {a b M : ℝ} {v : E} {f g : ℝ × E → F}
    (hf : Continuous f) (hg : Continuous g)
    (hsf : RadialAlias.RadiallySupported a b f) (hsg : RadialAlias.RadiallySupported a b g)
    (z : ℝ × E) :
    pastIntegral M v (fun x => f x + g x) z = pastIntegral M v f z + pastIntegral M v g z :=
  integral_add (shifted_integrable hf hsf z).integrableOn (shifted_integrable hg hsg z).integrableOn

/--
@isnad1 id=eq.4h9v.s7.4933f9771baa from=translated src=- shape=e19dc2ec vocab=f99d0510
-/
theorem totalIntegral_add {a b M : ℝ} {v : E} {f g : ℝ × E → F}
    (hf : Continuous f) (hg : Continuous g)
    (hsf : RadialAlias.RadiallySupported a b f) (hsg : RadialAlias.RadiallySupported a b g)
    (z : ℝ × E) :
    totalIntegral M v (fun x => f x + g x) z = totalIntegral M v f z + totalIntegral M v g z :=
  integral_add (shifted_integrable hf hsf z) (shifted_integrable hg hsg z)

/--
@isnad1 id=eq.4h10v.s7.313a41f9238a from=translated src=- shape=da130bb1 vocab=7b8f8c32
-/
theorem compactIntegral_add {a b M : ℝ} {v : E} {f g : ℝ × E → F}
    (hf : Continuous f) (hg : Continuous g)
    (hsf : RadialAlias.RadiallySupported a b f) (hsg : RadialAlias.RadiallySupported a b g)
    (χ : ℝ → ℝ) (z : ℝ × E) :
    compactIntegral χ M v (fun x => f x + g x) z =
      compactIntegral χ M v f z + compactIntegral χ M v g z := by
  simp only [compactIntegral, pastIntegral_add hf hg hsf hsg,
    totalIntegral_add hf hg hsf hsg, smul_add]
  abel

/--
@isnad1 id=eq.0h7v.s7.c3a09f13b5dd from=translated src=- shape=064b06bc vocab=4c654b74
-/
theorem pastIntegral_smul (M c : ℝ) (v : E) (f : ℝ × E → F) (z : ℝ × E) :
    pastIntegral M v (fun x => c • f x) z = c • pastIntegral M v f z := integral_smul c _

/--
@isnad1 id=eq.0h7v.s7.d362f810a95b from=translated src=- shape=064b06bc vocab=fd6fccb7
-/
theorem totalIntegral_smul (M c : ℝ) (v : E) (f : ℝ × E → F) (z : ℝ × E) :
    totalIntegral M v (fun x => c • f x) z = c • totalIntegral M v f z := integral_smul c _

/--
@isnad1 id=eq.0h8v.s7.c403acb69155 from=translated src=- shape=e4e59572 vocab=6cd9515a
-/
theorem compactIntegral_smul (χ : ℝ → ℝ) (M c : ℝ) (v : E) (f : ℝ × E → F) (z : ℝ × E) :
    compactIntegral χ M v (fun x => c • f x) z = c • compactIntegral χ M v f z := by
  simp only [compactIntegral, pastIntegral_smul, totalIntegral_smul, smul_sub]
  rw [smul_comm]

/--
@isnad1 id=radially.1h6v.s8.62142c0bde3f from=translated src=- shape=0e65c9e4 vocab=f10643d1
-/
theorem iteratedFDeriv_supported {a b : ℝ} {f : ℝ × E → F}
    (hs : RadialAlias.RadiallySupported a b f) (n : ℕ) :
    RadialAlias.RadiallySupported a b (iteratedFDeriv ℝ n f) :=
  (support_iteratedFDeriv_subset n).trans
    (closure_minimal hs (isClosed_Icc.preimage continuous_fst))

/--
@isnad1 id=contdiff.1h4v.s8.998002e88bd8 from=translated src=- shape=1ecebbee vocab=55807b40
-/
theorem iteratedFDeriv_contDiff {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) :=
  hf.iteratedFDeriv_right (by exact_mod_cast (le_top : (⊤ : ℕ∞) + (n : ℕ∞) ≤ ⊤))

/--
@isnad1 id=eq.2h8v.s7.513285c52e71 from=translated src=- shape=42c614f0 vocab=84aee65b
-/
theorem futureIntegral_eq_total_sub_past {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) :
    futureIntegral M v f z = totalIntegral M v f z - pastIntegral M v f z := by
  have h := past_add_future (M := M) (v := v) hf hs z
  exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using h)

/--
@isnad1 id=eq.2h6v.s10.6bf16f9dc6e5 from=translated src=- shape=93f6155d vocab=eee6b169
-/
theorem iteratedFDeriv_sub_of_smooth {f g : ℝ × E → F}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) (z : ℝ × E) :
    iteratedFDeriv ℝ n (fun y => f y - g y) z =
      iteratedFDeriv ℝ n f z - iteratedFDeriv ℝ n g z := by
  have hf' : ContDiff ℝ n f := hf.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  have hg' : ContDiff ℝ n g := hg.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  have heq : (fun y => f y - g y) = f + -g := by
    funext y
    exact sub_eq_add_neg _ _
  rw [heq]
  have hadd := iteratedFDeriv_add_apply (i := n) (x := z) (f := f) (g := -g)
    hf'.contDiffAt hg'.neg.contDiffAt
  rw [hadd, iteratedFDeriv_neg_apply]
  exact (sub_eq_add_neg _ _).symm

/--
@isnad1 id=le.4h9v.s7.d1864053c0ad from=translated src=- shape=4e3602f2 vocab=b74dc0df
-/
theorem futureIntegral_norm_le {a b M C : ℝ} {v : E} {f : ℝ × E → F}
    (hab : a ≤ b) (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f)
    (hbound : ∀ s ∈ Icc a b, ∀ Y : E, ‖f (s, Y)‖ ≤ C) (z : ℝ × E) :
    ‖futureIntegral M v f z‖ ≤ C * (b - a) := by
  have hnorm : RadialAlias.RadiallySupported a b (fun x => ‖f x‖) := by
    intro x hx
    exact hs (norm_ne_zero_iff.mp hx)
  calc
    ‖futureIntegral M v f z‖ ≤ ∫ u in Ioi (0 : ℝ), ‖f (shift M v z u)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, ‖f (shift M v z u)‖ :=
      setIntegral_le_integral (shifted_integrable hf hs z).norm
        (Eventually.of_forall fun _ => norm_nonneg _)
    _ ≤ ‖totalIntegral M v (fun x => ‖f x‖) z‖ := Real.le_norm_self _
    _ ≤ C * (b - a) := totalIntegral_norm_le (f := fun x => ‖f x‖) hab hf.norm hnorm
      (fun s hs Y => by simpa only [norm_norm] using hbound s hs Y) z

/-- The total integral agrees with the separately formalized radial alias.
@isnad1 id=eq.2h8v.s7.df704a7efbb3 from=translated src=- shape=554fce82 vocab=933723e4
-/
theorem totalIntegral_eq_wholeAlias {a b M : ℝ} {v : E} {f : ℝ × E → F}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) :
    totalIntegral M v f z = RadialAlias.wholeAlias M v (z.2 - (M * z.1) • v) f := by
  rw [totalIntegral_eq_radialInterval hf hs,
    ← RadialAlias.aliasIntegral_eq_wholeAlias hf hs]
  apply intervalIntegral.integral_congr
  intro s _
  apply congrArg f
  change (s, z.2 + (M * (s - z.1)) • v) =
    (s, z.2 - (M * z.1) • v + (M * s) • v)
  apply congrArg (fun y : E => (s, y))
  rw [mul_sub, sub_smul]
  abel

end Shifted

end NavierStokes.TransportPrimitive
