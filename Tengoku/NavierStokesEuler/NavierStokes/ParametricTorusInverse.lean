import Tengoku.NavierStokesEuler.NavierStokes.SmoothFourierData
import Tengoku.NavierStokesEuler.NavierStokes.TransportPrimitive
import Tengoku.Seed.Analysis.Calculus.SmoothSeries

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# The actual smooth torus inverse with an external real parameter

The coefficients are the integrals of the given function. Local uniform
decay is obtained from genuine derivatives on compact parameter intervals.
-/

noncomputable section

namespace NavierStokes.ParametricTorusInverse

open Set Filter MeasureTheory
open TorusInverse
open scoped Topology ContDiff BigOperators

abbrev Point := ℝ × Plane
abbrev Source := Point → ℂ

noncomputable def slice (f : Source) (p : ℝ) : Plane → ℂ := fun Y => f (p, Y)

def Periodic (f : Source) : Prop := ∀ p, SmoothFourierData.UnitPeriodic (slice f p)

noncomputable def parameterPartial (f : Source) (z : Point) : ℂ :=
  fderiv ℝ f z (1, 0)

noncomputable def torusXPartial (f : Source) (z : Point) : ℂ :=
  fderiv ℝ f z (0, (1, 0))

noncomputable def parameterJet (n : ℕ) (f : Source) : Source := parameterPartial^[n] f

noncomputable def torusXJet : ℕ → Source → Source
  | 0, f => f
  | n + 1, f => torusXPartial (torusXJet n f)

noncomputable def swapTorus (f : Source) : Source := fun z => f (z.1, (z.2.2, z.2.1))

noncomputable def coefficient (f : Source) (p : ℝ) (k : Frequency) : ℂ :=
  SmoothFourierData.coefficient (slice f p) k

noncomputable def mean (f : Source) (p : ℝ) : ℂ := coefficient f p 0

def ZeroMean (f : Source) : Prop := ∀ p, mean f p = 0

/--
@isnad1 id=eq.0h2v.s6.03260042f250 from=translated src=- shape=e1fda60e vocab=a01b4c0e
-/
theorem mean_eq_integral (f : Source) (p : ℝ) :
    mean f p = ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f (p, (x, y)) :=
  SmoothFourierData.coefficient_zero_eq_integral _

/--
@isnad1 id=contdiff.1h2v.s7.fedb18a18431 from=translated src=- shape=9e1b7104 vocab=53554a2a
-/
theorem slice_smooth {f : Source} (hf : ContDiff ℝ ∞ f) (p : ℝ) :
    ContDiff ℝ ∞ (slice f p) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

/--
@isnad1 id=contdiff.1h2v.s9.6eeefbcfb7fb from=translated src=- shape=c4a86728 vocab=671ba5ff
-/
theorem fixedPartial_smooth {f : Source} (hf : ContDiff ℝ ∞ f) (v : Point) :
    ContDiff ℝ ∞ (fun z => fderiv ℝ f z v) :=
  (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp (hf.fderiv_right (by simp))

/--
@isnad1 id=contdiff.1h1v.s7.9d6512028f25 from=translated src=- shape=0dd33416 vocab=323c4943
-/
theorem parameterPartial_smooth {f : Source} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (parameterPartial f) := fixedPartial_smooth hf (1, 0)

/--
@isnad1 id=contdiff.1h1v.s7.2904941ae805 from=translated src=- shape=0dd33416 vocab=dee416b7
-/
theorem torusXPartial_smooth {f : Source} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (torusXPartial f) := fixedPartial_smooth hf (0, (1, 0))

/--
@isnad1 id=periodic.1h2v.s9.484bcfc33986 from=translated src=- shape=38584e71 vocab=361e7878
-/
theorem fixedPartial_periodic {f : Source} (hp : Periodic f) (v : Point) :
    Periodic (fun z => fderiv ℝ f z v) := by
  intro p Y k
  have he : (fun z : Point => f (z + (0, ((k.1 : ℝ), (k.2 : ℝ))))) = f := by
    funext z
    change f (z.1 + 0, z.2 + ((k.1 : ℝ), (k.2 : ℝ))) = f (z.1, z.2)
    simpa [slice] using hp z.1 z.2 k
  have hd := congrArg (fun g : Source => fderiv ℝ g (p, Y)) he
  rw [fderiv_comp_add_right] at hd
  simpa only [slice, Prod.mk_add_mk, add_zero] using
    congrArg (fun L : Point →L[ℝ] ℂ => L v) hd

/--
@isnad1 id=periodic.1h1v.s3.d37424cf0897 from=translated src=- shape=2c86d966 vocab=8a588496
-/
theorem parameterPartial_periodic {f : Source} (hp : Periodic f) :
    Periodic (parameterPartial f) := fixedPartial_periodic hp (1, 0)

/--
@isnad1 id=periodic.1h1v.s3.b9656a9bca9e from=translated src=- shape=2c86d966 vocab=11e4ce22
-/
theorem torusXPartial_periodic {f : Source} (hp : Periodic f) :
    Periodic (torusXPartial f) := fixedPartial_periodic hp (0, (1, 0))

/--
@isnad1 id=contdiff.1h2v.s7.4a391b180043 from=translated src=- shape=a00f997a vocab=d1b13b5b
-/
theorem torusXJet_smooth {f : Source} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (torusXJet n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact torusXPartial_smooth ih

/--
@isnad1 id=contdiff.1h2v.s7.c8f44b67810f from=translated src=- shape=a00f997a vocab=7112b7b1
-/
theorem parameterJet_smooth {f : Source} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (parameterJet n f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
      rw [parameterJet, Function.iterate_succ_apply']
      exact parameterPartial_smooth ih

/--
@isnad1 id=periodic.1h2v.s3.697861859579 from=translated src=- shape=f56d9504 vocab=5426e96d
-/
theorem parameterJet_periodic {f : Source} (hp : Periodic f) (n : ℕ) :
    Periodic (parameterJet n f) := by
  induction n with
  | zero => exact hp
  | succ n ih =>
      rw [parameterJet, Function.iterate_succ_apply']
      exact parameterPartial_periodic ih

/--
@isnad1 id=contdiff.1h1v.s7.b3b0588886f2 from=translated src=- shape=0dd33416 vocab=9df810d2
-/
theorem swapTorus_smooth {f : Source} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (swapTorus f) :=
  hf.comp (contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst))

/--
@isnad1 id=hasderiv.1h3v.s7.755693058be6 from=translated src=- shape=6e312fef vocab=047d2a8d
-/
theorem parameter_slice_hasDerivAt {f : Source} (hf : ContDiff ℝ ∞ f)
    (p : ℝ) (Y : Plane) :
    HasDerivAt (fun q => f (q, Y)) (parameterPartial f (p, Y)) p := by
  exact ((hf.differentiable (by simp)) (p, Y)).hasFDerivAt.comp_hasDerivAt p
    ((hasDerivAt_id p).prodMk (hasDerivAt_const p Y))

/--
@isnad1 id=hasfderi.1h3v.s9.aacab9d49216 from=translated src=- shape=6bb44296 vocab=127728a6
-/
theorem slice_hasFDerivAt {f : Source} (hf : ContDiff ℝ ∞ f) (p : ℝ) (Y : Plane) :
    HasFDerivAt (slice f p)
      ((fderiv ℝ f (p, Y)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)) Y := by
  exact ((hf.differentiable (by simp)) (p, Y)).hasFDerivAt.comp Y
    ((hasFDerivAt_const p Y).prodMk (hasFDerivAt_id Y))

/--
@isnad1 id=eq.1h2v.s6.d4ca46275058 from=translated src=- shape=c9302617 vocab=55cca79b
-/
theorem slice_torusXPartial {f : Source} (hf : ContDiff ℝ ∞ f) (p : ℝ) :
    slice (torusXPartial f) p = SmoothFourierData.partialX (slice f p) := by
  funext Y
  symm
  exact congrArg (fun L : Plane →L[ℝ] ℂ => L (1, 0)) (slice_hasFDerivAt hf p Y).fderiv

/--
@isnad1 id=eq.1h3v.s6.c7d0d111f6ca from=translated src=- shape=2a058df4 vocab=3c08b489
-/
theorem slice_torusXJet {f : Source} (hf : ContDiff ℝ ∞ f) (n : ℕ) (p : ℝ) :
    slice (torusXJet n f) p = SmoothFourierData.xJet n (slice f p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [torusXJet, slice_torusXPartial (torusXJet_smooth hf n),
        SmoothFourierData.xJet_succ, ih]

noncomputable def weightedSource (k : Frequency) (f : Source) (q : (ℝ × ℝ) × ℝ) : ℂ :=
  SmoothFourierData.kernel k (q.2, q.1.2) * f (q.1.1, (q.2, q.1.2))

/-- Uniform polynomial decay on any fixed compact parameter interval,
derived from bounds for actual torus derivatives.
@isnad1 id=ex.2h4v.s7.36c5ad968352 from=translated src=- shape=b1715ee4 vocab=ccb98b2e
-/
theorem exists_uniform_coefficient_bound {f : Source} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f) (n : ℕ) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Icc a b, ∀ k,
      weight k ^ n * ‖coefficient f p k‖ ≤ C := by
  let K : Set Point := Icc a b ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C₀, h₀⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨C₁, h₁⟩ := hK.exists_bound_of_continuousOn
    (torusXJet_smooth hf n).continuous.continuousOn
  obtain ⟨C₂, h₂⟩ := hK.exists_bound_of_continuousOn
    (torusXJet_smooth (swapTorus_smooth hf) n).continuous.continuousOn
  let C := max 0 (max C₀ (max C₁ C₂))
  have hC : 0 ≤ C := le_max_left _ _
  have hC₀ : C₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₁ : C₁ ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC₂ : C₂ ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨3 ^ n * C, mul_nonneg (by positivity) hC, ?_⟩
  intro p hparam k
  apply SmoothFourierData.coefficient_polynomial_bound (slice_smooth hf p) (hp p) n
  · intro x hx y hy
    exact (h₀ (p, (x, y)) ⟨hparam, hx, hy⟩).trans hC₀
  · intro x hx y hy
    rw [← slice_torusXJet hf n p]
    exact (h₁ (p, (x, y)) ⟨hparam, hx, hy⟩).trans hC₁
  · intro x hx y hy
    change ‖SmoothFourierData.xJet n (slice (swapTorus f) p) (x, y)‖ ≤ C
    rw [← slice_torusXJet (swapTorus_smooth hf) n p]
    exact (h₂ (p, (x, y)) ⟨hparam, hx, hy⟩).trans hC₂

def PolynomialGrowth (m : Frequency → ℂ) : Prop :=
  ∃ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖m k‖ ≤ C * weight k ^ s

noncomputable def multiplierX (m : Frequency → ℂ) (k : Frequency) : ℂ := freqX k * m k
noncomputable def multiplierY (m : Frequency → ℂ) (k : Frequency) : ℂ := freqY k * m k

/--
@isnad1 id=polynomi.1h1v.s3.545732983e73 from=translated src=- shape=b6154235 vocab=41c79242
-/
theorem PolynomialGrowth.mulX {m : Frequency → ℂ} (hm : PolynomialGrowth m) :
    PolynomialGrowth (multiplierX m) := by
  obtain ⟨s, C, hC, hm⟩ := hm
  refine ⟨s + 1, ‖omega‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
  intro k
  have hw := (weight_pos k).le
  calc
    ‖multiplierX m k‖ = ‖freqX k‖ * ‖m k‖ := norm_mul _ _
    _ ≤ (‖omega‖ * weight k) * (C * weight k ^ s) :=
      mul_le_mul (norm_freqX_le k) (hm k) (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_succ]; ring

/--
@isnad1 id=polynomi.1h1v.s3.d9d5ec47ca5f from=translated src=- shape=b6154235 vocab=3abf8d94
-/
theorem PolynomialGrowth.mulY {m : Frequency → ℂ} (hm : PolynomialGrowth m) :
    PolynomialGrowth (multiplierY m) := by
  obtain ⟨s, C, hC, hm⟩ := hm
  refine ⟨s + 1, ‖omega‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
  intro k
  have hw := (weight_pos k).le
  calc
    ‖multiplierY m k‖ = ‖freqY k‖ * ‖m k‖ := norm_mul _ _
    _ ≤ (‖omega‖ * weight k) * (C * weight k ^ s) :=
      mul_le_mul (norm_freqY_le k) (hm k) (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_succ]; ring

/--
@isnad1 id=polynomi.0h1v.s2.9edc9763a54a from=translated src=- shape=76a08d12 vocab=307357aa
-/
theorem inverseMultiplier_growth (d : Direction) : PolynomialGrowth (multiplier d) :=
  ⟨1, 6 * ‖omega⁻¹‖, by positivity, fun k => by simpa using norm_multiplier_le d k⟩

/--
@isnad1 id=rapid.2h2v.s4.2be0fe804672 from=translated src=- shape=9d4756f6 vocab=9d06eac1
-/
theorem PolynomialGrowth.rapid_mul {m a : Frequency → ℂ} (hm : PolynomialGrowth m)
    (ha : Rapid a) : Rapid (fun k => m k * a k) := by
  obtain ⟨s, C, hC, hm⟩ := hm
  intro n
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (weight_pos k).le n) (norm_nonneg _))
    _ ((ha (n + s)).mul_left C)
  intro k
  have hw := (weight_pos k).le
  calc
    weight k ^ n * ‖m k * a k‖ = weight k ^ n * (‖m k‖ * ‖a k‖) := by rw [norm_mul]
    _ ≤ weight k ^ n * ((C * weight k ^ s) * ‖a k‖) := by
      gcongr
      exact hm k
    _ = _ := by rw [pow_add]; ring

/--
@isnad1 id=le.3h6v.s7.8a76c384f387 from=translated src=- shape=6ab66d6f vocab=f153a4b8
-/
theorem multiplied_coeff_bound {m a : Frequency → ℂ} {s : ℕ} {C B : ℝ}
    (hC : 0 ≤ C) (hm : ∀ k, ‖m k‖ ≤ C * weight k ^ s)
    (ha : ∀ k, weight k ^ (s + 4) * ‖a k‖ ≤ B) (k : Frequency) :
    ‖m k * a k‖ ≤ (C * B) * (weight k ^ 4)⁻¹ := by
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos (weight_pos k) 4)).mpr
  calc
    ‖m k * a k‖ * weight k ^ 4 ≤
        ((C * weight k ^ s) * ‖a k‖) * weight k ^ 4 := by
      rw [norm_mul]
      gcongr
      exact hm k
    _ = C * (weight k ^ (s + 4) * ‖a k‖) := by rw [pow_add]; ring
    _ ≤ C * B := mul_le_mul_of_nonneg_left (ha k) hC

/--
@isnad1 id=ex.3h4v.s7.26d16da3970b from=translated src=- shape=1a735b73 vocab=77f13e4b
-/
theorem uniform_multiplied_coeff_bound {m : Frequency → ℂ} (hm : PolynomialGrowth m)
    {f : Source} (hf : ContDiff ℝ ∞ f) (hp : Periodic f) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Icc a b, ∀ k,
      ‖m k * coefficient f p k‖ ≤ C * (weight k ^ 4)⁻¹ := by
  obtain ⟨s, M, hM, hm⟩ := hm
  obtain ⟨B, hB, hbound⟩ := exists_uniform_coefficient_bound hf hp (s + 4) a b
  exact ⟨M * B, mul_nonneg hM hB, fun p hp k => multiplied_coeff_bound hM hm (hbound p hp) k⟩

/--
@isnad1 id=rapid.3h3v.s6.a3d1e1f87662 from=translated src=- shape=7b6b8ec9 vocab=a2ff3e08
-/
theorem multiplied_coeff_rapid {m : Frequency → ℂ} (hm : PolynomialGrowth m)
    {f : Source} (hf : ContDiff ℝ ∞ f) (hp : Periodic f) (p : ℝ) :
    Rapid (fun k => m k * coefficient f p k) :=
  hm.rapid_mul (SmoothFourierData.rapid_coefficient (slice_smooth hf p) (hp p))

noncomputable def jointDP : Point →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ Plane
noncomputable def jointDX : Point →L[ℝ] ℝ :=
  TorusInverse.dx.comp (ContinuousLinearMap.snd ℝ ℝ Plane)
noncomputable def jointDY : Point →L[ℝ] ℝ :=
  TorusInverse.dy.comp (ContinuousLinearMap.snd ℝ ℝ Plane)

noncomputable def directionalPartial (d : Direction) (f : Source) (z : Point) : ℂ :=
  fderiv ℝ f z (0, vector d)

/--
@isnad1 id=eq.0h1v.s3.acdb5bfe88a6 from=translated src=- shape=5b483ac0 vocab=c095654a
-/
@[simp] theorem parameterJet_zero (f : Source) : parameterJet 0 f = f := rfl

/--
@isnad1 id=eq.0h2v.s4.53c403f5bce5 from=translated src=- shape=442880ac vocab=d7d9c977
-/
theorem parameterJet_succ (n : ℕ) (f : Source) :
    parameterJet (n + 1) f = parameterPartial (parameterJet n f) :=
  Function.iterate_succ_apply' _ _ _

/-- A genuine mixed coordinate jet: first actual parameter derivatives, then
the indicated word of actual torus-coordinate derivatives.-/
noncomputable def mixedJet (q : ℕ) (w : List Bool) (f : Source) (z : Point) : ℂ :=
  derivativeWord w (slice (parameterJet q f) z.1) z.2

noncomputable def mixedLossConstant (r : ℕ) : ℝ :=
  ((6 * ‖omega⁻¹‖) * ‖omega‖ ^ r) * 3 ^ (r + 5) *
    ∑' k : Frequency, (weight k ^ 4)⁻¹

/--
@isnad1 id=le.0h1v.s3.ce7f48ab7695 from=translated src=- shape=b9369acb vocab=b70440ac
-/
theorem mixedLossConstant_nonneg (r : ℕ) : 0 ≤ mixedLossConstant r := by
  unfold mixedLossConstant
  positivity

end NavierStokes.ParametricTorusInverse
