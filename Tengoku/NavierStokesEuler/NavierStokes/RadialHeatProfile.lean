import Tengoku.NavierStokesEuler.NavierStokes.SmoothParameterIntegral
import Tengoku.Seed.Analysis.SpecialFunctions.Gamma.Basic
import Tengoku.Seed.Analysis.SpecialFunctions.Pow.Deriv
import Tengoku.Seed.Analysis.Calculus.FDeriv.Extend

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# The radial heat continuation profile

The profile is defined by the actual gamma-normalized improper integral in
Lemma 4.4. Its derivative kernels have gamma-integrable bounds on the whole
closed half-line of nonnegative profile arguments.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace NavierStokes.RadialHeatProfile

/-- The unsigned kernel for the `n`-th derivative.-/
def kernel (a : ℝ) (n : ℕ) (z v : ℝ) : ℝ :=
  Real.exp (-v) * v ^ (a + (n : ℝ) - 1) * (1 + z * v) ^ (1 - a - (n : ℝ))

def moment (a : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), kernel a n z v

/-- The manuscript's normalized radial heat profile, with `a = 1 + h`.-/
def profile (a z : ℝ) : ℝ := (Real.Gamma a)⁻¹ * moment a 0 z

/--
@isnad1 id=le.2h2v.s5.7f6fd17eb56b from=translated src=- shape=e8fc81fe vocab=7b7bf493
-/
theorem base_one_le {z v : ℝ} (hz : 0 ≤ z) (hv : 0 ≤ v) : 1 ≤ 1 + z * v :=
  le_add_of_nonneg_right (mul_nonneg hz hv)

/--
@isnad1 id=lt.2h2v.s5.a03e42082951 from=translated src=- shape=3005a231 vocab=caf967d0
-/
theorem base_pos {z v : ℝ} (hz : 0 ≤ z) (hv : 0 ≤ v) : 0 < 1 + z * v :=
  lt_of_lt_of_le zero_lt_one (base_one_le hz hv)

/--
@isnad1 id=lt.2h4v.s5.c90182c79086 from=translated src=- shape=319b9a6d vocab=f178df7c
-/
theorem kernel_pos (a : ℝ) (n : ℕ) {z v : ℝ} (hz : 0 ≤ z) (hv : 0 < v) :
    0 < kernel a n z v :=
  mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hv _))
    (Real.rpow_pos_of_pos (base_pos hz hv.le) _)

/--
@isnad1 id=le.3h4v.s6.eb3d87e0a917 from=translated src=- shape=473d214d vocab=fed33bd3
-/
theorem kernel_le_gamma {a : ℝ} (ha : 1 < a) (n : ℕ) {z v : ℝ}
    (hz : 0 ≤ z) (hv : 0 < v) :
    kernel a n z v ≤ Real.exp (-v) * v ^ (a + (n : ℝ) - 1) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hp : (1 + z * v) ^ (1 - a - (n : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (base_one_le hz hv.le) (by linarith)
  exact (mul_le_mul_of_nonneg_left hp
    (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hv _).le)).trans_eq (mul_one _)

/--
@isnad1 id=le.3h4v.s6.a899c1882a9a from=translated src=- shape=40fa5add vocab=dd4f3db8
-/
theorem kernel_norm_le_gamma {a : ℝ} (ha : 1 < a) (n : ℕ) {z v : ℝ}
    (hz : 0 ≤ z) (hv : 0 < v) :
    ‖kernel a n z v‖ ≤ Real.exp (-v) * v ^ (a + (n : ℝ) - 1) := by
  rw [Real.norm_eq_abs, abs_of_pos (kernel_pos a n hz hv)]
  exact kernel_le_gamma ha n hz hv

/--
@isnad1 id=continuo.1h3v.s5.66acf2dbccf4 from=translated src=- shape=083ded9c vocab=99f93ccf
-/
theorem kernel_continuousOn_v (a : ℝ) (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ContinuousOn (kernel a n z) (Ioi 0) := by
  intro v hv
  have hp : ContinuousAt (fun v : ℝ => v ^ (a + (n : ℝ) - 1)) v :=
    continuousAt_id.rpow_const (Or.inl (show 0 < v from hv).ne')
  have hb : ContinuousAt (fun v : ℝ => (1 + z * v) ^ (1 - a - (n : ℝ))) v :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow_const
      (Or.inl (base_pos hz (show 0 < v from hv).le).ne')
  have he : ContinuousAt (fun v : ℝ => Real.exp (-v)) v :=
    (Real.continuous_exp.comp continuous_neg).continuousAt
  exact ((he.fun_mul hp).fun_mul hb).continuousWithinAt

/--
@isnad1 id=integrab.2h3v.s6.39d2d7ba8873 from=translated src=- shape=3e8b5909 vocab=f9594b90
-/
theorem kernel_integrable {a : ℝ} (ha : 1 < a) (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    IntegrableOn (kernel a n z) (Ioi 0) := by
  have hga : 0 < a + (n : ℝ) := by positivity
  apply (Real.GammaIntegral_convergent hga).mono'
    ((kernel_continuousOn_v a n hz).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  exact kernel_norm_le_gamma ha n hz hv

/--
@isnad1 id=hasderiv.2h4v.s6.d079773e10c2 from=translated src=- shape=53dc3aef vocab=4bab8b33
-/
theorem kernel_hasDerivAt_z (a : ℝ) (n : ℕ) {z v : ℝ} (hz : 0 ≤ z) (hv : 0 < v) :
    HasDerivAt (fun z => kernel a n z v)
      ((1 - a - (n : ℝ)) * kernel a (n + 1) z v) z := by
  have hd := (((hasDerivAt_id z).mul_const v).const_add 1).rpow_const
    (p := 1 - a - (n : ℝ)) (Or.inl (base_pos hz hv.le).ne')
  have hvpow : v ^ (a + ((n + 1 : ℕ) : ℝ) - 1) =
      v ^ (a + (n : ℝ) - 1) * v := by
    rw [show a + ((n + 1 : ℕ) : ℝ) - 1 = (a + (n : ℝ) - 1) + 1 by push_cast; ring,
      Real.rpow_add_one hv.ne']
  convert! hd.const_mul (Real.exp (-v) * v ^ (a + (n : ℝ) - 1)) using 1
  dsimp [kernel]
  rw [hvpow]
  have he : 1 - a - ((n + 1 : ℕ) : ℝ) = (1 - a - (n : ℝ)) - 1 := by push_cast; ring
  rw [he]
  ring

/--
@isnad1 id=lt.2h3v.s5.4fde6d2d8a5a from=translated src=- shape=789ee83e vocab=148dc7e3
-/
theorem moment_pos {a : ℝ} (ha : 1 < a) (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    0 < moment a n z := by
  have hs : Function.support (kernel a n z) ∩ Ioi 0 = Ioi 0 := by
    rw [inter_eq_right]
    intro v hv
    exact (kernel_pos a n hz hv).ne'
  unfold moment
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · rw [hs, Real.volume_Ioi, ← ENNReal.ofReal_zero]
    exact ENNReal.ofReal_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact (kernel_pos a n hz hv).le
  · exact kernel_integrable ha n hz

/--
@isnad1 id=le.2h3v.s5.88074f11ab31 from=translated src=- shape=b3df9791 vocab=08e0edca
-/
theorem moment_le_gamma {a : ℝ} (ha : 1 < a) (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    moment a n z ≤ Real.Gamma (a + (n : ℝ)) := by
  have hga : 0 < a + (n : ℝ) := by positivity
  rw [Real.Gamma_eq_integral hga]
  apply integral_mono_ae (kernel_integrable ha n hz) (Real.GammaIntegral_convergent hga)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  exact kernel_le_gamma ha n hz hv

/--
@isnad1 id=eq.1h2v.s5.7a27ceb039a8 from=translated src=- shape=d40df63c vocab=2d02a916
-/
theorem moment_zero {a : ℝ} (ha : 1 < a) (n : ℕ) :
    moment a n 0 = Real.Gamma (a + (n : ℝ)) := by
  have hga : 0 < a + (n : ℝ) := by positivity
  simp only [moment, kernel, zero_mul, add_zero, Real.one_rpow, mul_one]
  exact (Real.Gamma_eq_integral hga).symm

/--
@isnad1 id=lt.2h2v.s5.4728a8ae9446 from=translated src=- shape=42f03e2c vocab=f3fa57a5
-/
theorem profile_pos {a z : ℝ} (ha : 1 < a) (hz : 0 ≤ z) : 0 < profile a z :=
  mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (zero_lt_one.trans ha))) (moment_pos ha 0 hz)

/--
@isnad1 id=eq.1h1v.s4.bc1cd329a666 from=translated src=- shape=cb752352 vocab=190c5d07
-/
theorem profile_zero {a : ℝ} (ha : 1 < a) : profile a 0 = 1 := by
  rw [profile, moment_zero ha]
  simp [(Real.Gamma_pos_of_pos (zero_lt_one.trans ha)).ne']

/--
@isnad1 id=le.2h2v.s5.363436e0ce57 from=translated src=- shape=fe11b30f vocab=f3fa57a5
-/
theorem profile_le_one {a z : ℝ} (ha : 1 < a) (hz : 0 ≤ z) : profile a z ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left (moment_le_gamma ha 0 hz)
    (inv_pos.mpr (Real.Gamma_pos_of_pos (zero_lt_one.trans ha))).le
  simpa [profile, (Real.Gamma_pos_of_pos (zero_lt_one.trans ha)).ne'] using h

/-- Continuity includes the endpoint, by a bound independent of `z ≥ 0`.
@isnad1 id=continuo.1h2v.s5.5f5c392068ae from=translated src=- shape=ffb02290 vocab=74879c89
-/
theorem moment_continuousOn {a : ℝ} (ha : 1 < a) (n : ℕ) :
    ContinuousOn (moment a n) (Ici 0) := by
  apply continuousOn_of_dominated
    (bound := fun v : ℝ => Real.exp (-v) * v ^ (a + (n : ℝ) - 1))
  · intro z hz
    exact (kernel_continuousOn_v a n hz).aestronglyMeasurable measurableSet_Ioi
  · intro z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact kernel_norm_le_gamma ha n hz hv
  · exact Real.GammaIntegral_convergent (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    intro z hz
    exact (kernel_hasDerivAt_z a n hz hv).continuousAt.continuousWithinAt

/-- Falling coefficients of the genuine derivative kernels.-/
noncomputable def derivativeCoeff (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => derivativeCoeff a n * (1 - a - (n : ℝ))

def profileJet (a : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  (Real.Gamma a)⁻¹ * derivativeCoeff a n * moment a n z

/-! ## The vanishing boundary term and the actual ODE -/

def boundaryTerm (a z v : ℝ) : ℝ :=
  Real.exp (-v) * v ^ a * (1 + z * v) ^ (-a)

/--
@isnad1 id=eq.1h2v.s6.32195e4b91c6 from=translated src=- shape=c63cbc60 vocab=4daac01f
-/
theorem rpow_add_two {x : ℝ} (hx : 0 < x) (p : ℝ) :
    x ^ (p + 2) = x ^ p * x ^ (2 : ℕ) := by
  rw [Real.rpow_add hx, Real.rpow_two]

/--
@isnad1 id=eq.1h2v.s5.9584a34d2a14 from=translated src=- shape=e2835091 vocab=ddbb174b
-/
theorem boundaryTerm_zero {a : ℝ} (ha : 1 < a) (z : ℝ) : boundaryTerm a z 0 = 0 := by
  simp [boundaryTerm, Real.zero_rpow (ne_of_gt (zero_lt_one.trans ha))]

/--
@isnad1 id=tendsto.2h2v.s5.36a08f5a444e from=translated src=- shape=8029a5f7 vocab=0d790046
-/
theorem boundaryTerm_tendsto_zero {a z : ℝ} (ha : 1 < a) (hz : 0 ≤ z) :
    Tendsto (boundaryTerm a z) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun v : ℝ => Real.exp (-v) * v ^ a)
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with v hv
    have hb : 0 < boundaryTerm a z v :=
      mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hv _))
        (Real.rpow_pos_of_pos (base_pos hz hv.le) _)
    rw [Real.norm_eq_abs, abs_of_pos hb]
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos (base_one_le hz hv.le) (by linarith : -a ≤ 0))
      (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hv a)).le).trans_eq (mul_one _)
  · simpa only [neg_one_mul, mul_neg_one, mul_comm] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a 1 zero_lt_one

/-! ## Strict slope control and a quantitative first-order estimate -/

/--
@isnad1 id=lt.2h3v.s6.3e7f72ec356e from=translated src=- shape=2c4d058f vocab=e9491853
-/
theorem kernel_slope_gap_pos (a : ℝ) {z v : ℝ} (hz : 0 ≤ z) (hv : 0 < v) :
    0 < kernel a 0 z v - z * kernel a 1 z v := by
  have hv1 : v ^ a = v ^ (a - 1) * v := by
    convert! Real.rpow_add_one hv.ne' (a - 1) using 1
    congr 1
    ring
  have hb1 : (1 + z * v) ^ (1 - a) = (1 + z * v) ^ (-a) * (1 + z * v) := by
    convert! Real.rpow_add_one (base_pos hz hv.le).ne' (-a) using 1
    congr 1
    ring
  have he : kernel a 0 z v - z * kernel a 1 z v =
      Real.exp (-v) * v ^ (a - 1) * (1 + z * v) ^ (-a) := by
    simp only [kernel, Nat.cast_zero, Nat.cast_one, add_zero, sub_zero]
    rw [show a + 1 - 1 = a by ring, show 1 - a - 1 = -a by ring, hv1, hb1]
    ring
  rw [he]
  exact mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hv _))
    (Real.rpow_pos_of_pos (base_pos hz hv.le) _)

/--
@isnad1 id=lt.2h2v.s6.723afae7d152 from=translated src=- shape=67f10091 vocab=e3121005
-/
theorem moment_slope_gap_pos {a z : ℝ} (ha : 1 < a) (hz : 0 ≤ z) :
    0 < moment a 0 z - z * moment a 1 z := by
  let f := fun v => kernel a 0 z v - z * kernel a 1 z v
  have hi : IntegrableOn f (Ioi 0) :=
    (kernel_integrable ha 0 hz).sub ((kernel_integrable ha 1 hz).const_mul z)
  have hs : Function.support f ∩ Ioi 0 = Ioi 0 := by
    rw [inter_eq_right]
    intro v hv
    exact (kernel_slope_gap_pos a hz hv).ne'
  have hp : 0 < ∫ v in Ioi 0, f v := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · rw [hs, Real.volume_Ioi, ← ENNReal.ofReal_zero]
      exact ENNReal.ofReal_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact (kernel_slope_gap_pos a hz hv).le
    · exact hi
  have he := integral_sub (kernel_integrable ha 0 hz)
    ((kernel_integrable ha 1 hz).const_mul z)
  simp only [integral_const_mul] at he
  simpa only [f, he, moment] using hp

/-! ## The radial heat equation with the source exponent -/

/-- This is `-A`, since `A = 1/2 + h` and `a = 1 + h`.-/
def spatialExponent (a : ℝ) : ℝ := 1 / 2 - a

/-- The physical profile in the coordinate `s = r²/2`, at backward time `τ`.-/
def spatialProfile (a τ s : ℝ) : ℝ :=
  s ^ spatialExponent a * profile a (2 * τ / s)

def spatialFirst (a τ s : ℝ) : ℝ :=
  s ^ (spatialExponent a - 1) *
    (spatialExponent a * profile a (2 * τ / s) -
      (2 * τ / s) * profileJet a 1 (2 * τ / s))

def spatialSecond (a τ s : ℝ) : ℝ :=
  s ^ (spatialExponent a - 2) *
    (spatialExponent a * (spatialExponent a - 1) * profile a (2 * τ / s) -
      2 * (spatialExponent a - 1) * (2 * τ / s) * profileJet a 1 (2 * τ / s) +
      (2 * τ / s) ^ 2 * profileJet a 2 (2 * τ / s))

/--
@isnad1 id=hasderiv.1h2v.s6.e8165319a82c from=translated src=- shape=6f7e0109 vocab=9df46e10
-/
theorem ratio_hasDerivAt {τ s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => 2 * τ / s) (-(2 * τ) / s ^ 2) s := by
  simpa only [id_eq, zero_mul, mul_one, zero_sub] using
    (hasDerivAt_const s (2 * τ)).fun_div (hasDerivAt_id s) hs.ne'

/-- The radial velocity profile in physical radius and backward time.-/
def radialProfile (a τ r : ℝ) : ℝ := spatialProfile a τ (r ^ 2 / 2)

def radialFirst (a τ r : ℝ) : ℝ := spatialFirst a τ (r ^ 2 / 2) * r

def radialSecond (a τ r : ℝ) : ℝ :=
  spatialSecond a τ (r ^ 2 / 2) * r ^ 2 + spatialFirst a τ (r ^ 2 / 2)

/--
@isnad1 id=hasderiv.0h1v.s6.3b23ef0f10c6 from=translated src=- shape=a5b4493c vocab=6ab2fa95
-/
theorem radiusSquared_hasDerivAt (r : ℝ) :
    HasDerivAt (fun r : ℝ => r ^ 2 / 2) r r := by
  convert! ((hasDerivAt_id r).pow 2).div_const 2 using 1
  simp

/-- This is exactly the displayed integral in Lemma 4.4.
@isnad1 id=eq.0h2v.s7.55ad0eee42aa from=translated src=- shape=4980f584 vocab=4338c6b2
-/
theorem profile_eq_integral (a z : ℝ) :
    profile a z = (Real.Gamma a)⁻¹ *
      ∫ v in Ioi (0 : ℝ), Real.exp (-v) * v ^ (a - 1) * (1 + z * v) ^ (1 - a) := by
  simp only [profile, moment, kernel, Nat.cast_zero, add_zero, sub_zero]

/-- The physical power is exactly `s^(-A)`, where `A = 1/2 + h`.
@isnad1 id=eq.0h3v.s7.fd5e964f46f5 from=translated src=- shape=cdc44143 vocab=3458e6fb
-/
theorem radialProfile_source_formula (h τ r : ℝ) :
    radialProfile (1 + h) τ r =
      (r ^ 2 / 2) ^ (-(1 / 2 + h)) * profile (1 + h) (2 * τ / (r ^ 2 / 2)) := by
  simp only [radialProfile, spatialProfile, spatialExponent]
  congr 2
  ring

end NavierStokes.RadialHeatProfile
