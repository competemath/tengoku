import Tengoku.Seed.Analysis.Calculus.ParametricIntegral
import Tengoku.Seed.Analysis.Complex.CauchyIntegral
import Tengoku.Seed.Analysis.Complex.RealDeriv
import Tengoku.Seed.Analysis.SpecialFunctions.Complex.LogDeriv
import Tengoku.Seed.Analysis.SpecialFunctions.Pow.Real
import Tengoku.Seed.Analysis.SpecialFunctions.ImproperIntegrals
import Tengoku.Seed.MeasureTheory.Group.Integral
import Tengoku.Seed.MeasureTheory.Integral.Bochner.Set
import Tengoku.Seed.Tactic.Linarith
import Tengoku.Seed.Tactic.Positivity
import Tengoku.Seed.Tactic.Ring

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# The pressure datum from a nonnegative weighted schedule

The clock weights and bounded exponents are fixed input functions. Regularity
of the pressure is deduced from the integral, not assumed as an input.
-/

noncomputable section

namespace NavierStokes.PressureDatum

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

/-- Real form of `(1 + η²)^(-2a)`.-/
def kernel (a η : ℝ) : ℝ := Real.exp (-2 * a * Real.log (1 + η ^ 2))

def pressure (g a : ℝ → ℝ) (η : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ y, g y * kernel (a y) η

/-- Sufficient hypotheses on the fixed clock data. No pressure derivatives occur here.-/
structure Admissible (g a : ℝ → ℝ) (A : ℝ) : Prop where
  cap_nonneg : 0 ≤ A
  integrable : Integrable g
  nonneg : ∀ y, 0 ≤ g y
  measurable : Measurable a
  exponent_nonneg : ∀ y, 0 ≤ a y
  exponent_le : ∀ y, a y ≤ A

/--
@isnad1 id=eq.0h2v.s6.4af3e3aa0891 from=translated src=- shape=ba39a509 vocab=d1d6b264
-/
theorem kernel_eq_rpow (a η : ℝ) : kernel a η = (1 + η ^ 2) ^ (-2 * a) := by
  rw [Real.rpow_def_of_pos (by positivity : 0 < 1 + η ^ 2)]
  simp [kernel, mul_comm]

/--
@isnad1 id=lt.0h2v.s4.e38b07e13873 from=translated src=- shape=a120b2a8 vocab=ed8c6835
-/
theorem kernel_pos (a η : ℝ) : 0 < kernel a η := Real.exp_pos _

/--
@isnad1 id=le.1h2v.s4.e814ecf20c46 from=translated src=- shape=c89cfe8b vocab=0fd2c8d6
-/
theorem kernel_le_one {a : ℝ} (ha : 0 ≤ a) (η : ℝ) : kernel a η ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have hl : 0 ≤ Real.log (1 + η ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg η])
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hl

/--
@isnad1 id=le.1h3v.s4.399e26237577 from=translated src=- shape=0e35ca8a vocab=0fd2c8d6
-/
theorem kernel_antitone {a b : ℝ} (hab : a ≤ b) (η : ℝ) :
    kernel b η ≤ kernel a η := by
  apply Real.exp_le_exp.mpr
  have hl : 0 ≤ Real.log (1 + η ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg η])
  exact mul_le_mul_of_nonneg_right (by linarith) hl

/--
@isnad1 id=eq.0h2v.s3.fe82dc5fc16f from=translated src=- shape=6be742d9 vocab=955187f3
-/
@[simp] theorem kernel_neg (a η : ℝ) : kernel a (-η) = kernel a η := by
  simp [kernel]

/--
@isnad1 id=eq.0h3v.s4.b8b0081c6d07 from=translated src=- shape=a1ab5510 vocab=0ab63d85
-/
@[simp] theorem pressure_neg (g a : ℝ → ℝ) (η : ℝ) :
    pressure g a (-η) = pressure g a η := by simp [pressure]

/--
@isnad1 id=measurab.1h2v.s4.4f586862f4e8 from=translated src=- shape=d241c3e3 vocab=0e0cbe0e
-/
theorem kernel_measurable {a : ℝ → ℝ} (ha : Measurable a) (η : ℝ) :
    Measurable (fun y => kernel (a y) η) := by
  exact (Real.continuous_exp.measurable.comp
    ((measurable_const.mul ha).mul_const (Real.log (1 + η ^ 2))))

/--
@isnad1 id=integrab.1h4v.s6.2d6c73fd6f45 from=translated src=- shape=fc5216f8 vocab=0553327a
-/
theorem integrable_kernel {g a : ℝ → ℝ} {A : ℝ}
    (h : Admissible g a A) (η : ℝ) : Integrable (fun y => g y * kernel (a y) η) := by
  apply h.integrable.mono'
    (h.integrable.aestronglyMeasurable.mul (kernel_measurable h.measurable η).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun y => by
    change ‖g y * kernel (a y) η‖ ≤ g y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.nonneg y) (kernel_pos _ _).le)]
    exact mul_le_of_le_one_right (h.nonneg y) (kernel_le_one (h.exponent_nonneg y) η)

/--
@isnad1 id=le.1h4v.s4.dd91b268eb6c from=translated src=- shape=b186aae2 vocab=6e139cf0
-/
theorem pressure_nonpos {g a : ℝ → ℝ} {A : ℝ}
    (h : Admissible g a A) (η : ℝ) : pressure g a η ≤ 0 := by
  apply mul_nonpos_of_nonpos_of_nonneg (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  exact integral_nonneg fun y => mul_nonneg (h.nonneg y) (kernel_pos _ _).le

/--
@isnad1 id=le.1h4v.s6.1eda0045a519 from=translated src=- shape=d1120473 vocab=9d25adac
-/
theorem pressure_le_mass {g a : ℝ → ℝ} {A : ℝ}
    (h : Admissible g a A) (η : ℝ) :
    pressure g a η ≤ -(1 / 2 : ℝ) * kernel A η * ∫ y, g y := by
  have hm : (∫ y, g y * kernel A η) ≤ ∫ y, g y * kernel (a y) η :=
    integral_mono (h.integrable.mul_const _) (integrable_kernel h η)
      (fun y => mul_le_mul_of_nonneg_left (kernel_antitone (h.exponent_le y) η) (h.nonneg y))
  rw [integral_mul_const] at hm
  dsimp [pressure]
  nlinarith

/-- Shifting the logarithmic clock leaves the datum unchanged.
@isnad1 id=eq.0h4v.s5.cef141aea047 from=translated src=- shape=99311449 vocab=f29d8647
-/
theorem pressure_translate (g a : ℝ → ℝ) (c η : ℝ) :
    pressure (fun y => g (y + c)) (fun y => a (y + c)) η = pressure g a η := by
  unfold pressure
  rw [integral_add_right_eq_self (fun y => g y * kernel (a y) η) c]

/-- A strip containing the complete real axis and therefore `[-1,1]`.-/
def strip : Set ℂ := {z | |z.im| < (1 / 2 : ℝ)}

/--
@isnad1 id=isopen.0h0v.s4.d12ee969d97a from=translated src=- shape=25b03439 vocab=8c9d79a0
-/
theorem strip_open : IsOpen strip :=
  isOpen_lt (Complex.continuous_im.abs) continuous_const

/--
@isnad1 id=mem.0h1v.s3.af8e7dcafeeb from=translated src=- shape=e95f144f vocab=56850d9d
-/
@[simp] theorem real_mem_strip (η : ℝ) : (η : ℂ) ∈ strip := by
  norm_num [strip]

/--
@isnad1 id=mem.1h1v.s5.1870c2e45aa2 from=translated src=- shape=98746e57 vocab=8ed6b60d
-/
theorem base_mem_slitPlane {z : ℂ} (hz : z ∈ strip) :
    1 + z ^ 2 ∈ Complex.slitPlane := by
  apply Or.inl
  have him := abs_lt.mp (show |z.im| < (1 / 2 : ℝ) from hz)
  simp only [Complex.add_re, Complex.one_re, pow_two, Complex.mul_re]
  nlinarith [sq_nonneg z.re, sq_nonneg (z.im - 1 / 2), sq_nonneg (z.im + 1 / 2)]

def complexKernel (a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((-2 * (a : ℂ)) * Complex.log (1 + z ^ 2))

def complexKernelDeriv (a : ℝ) (z : ℂ) : ℂ :=
  complexKernel a z * ((-2 * (a : ℂ)) * ((1 + z ^ 2)⁻¹ * (2 * z)))

/--
@isnad1 id=continuo.0h1v.s4.f46d049cad82 from=translated src=- shape=837319fa vocab=b74e6eaf
-/
theorem continuous_complexKernel_parameter (z : ℂ) :
    Continuous (fun b : ℝ => complexKernel b z) := by
  unfold complexKernel
  fun_prop

/--
@isnad1 id=continuo.1h1v.s6.ef34acddeaea from=translated src=- shape=6f53916a vocab=50bb962d
-/
theorem continuousOn_complexKernel {s : Set (ℝ × ℂ)}
    (hs : ∀ p ∈ s, p.2 ∈ strip) :
    ContinuousOn (fun p : ℝ × ℂ => complexKernel p.1 p.2) s := by
  have hb : Continuous (fun p : ℝ × ℂ => 1 + p.2 ^ 2) := by fun_prop
  have ha : Continuous (fun p : ℝ × ℂ => -2 * (p.1 : ℂ)) := by fun_prop
  exact (ha.continuousOn.mul (hb.continuousOn.clog
    (fun p hp => base_mem_slitPlane (hs p hp)))).cexp

/--
@isnad1 id=continuo.1h1v.s6.8132199b3be4 from=translated src=- shape=6f53916a vocab=380a3238
-/
theorem continuousOn_complexKernelDeriv {s : Set (ℝ × ℂ)}
    (hs : ∀ p ∈ s, p.2 ∈ strip) :
    ContinuousOn (fun p : ℝ × ℂ => complexKernelDeriv p.1 p.2) s := by
  have hb : Continuous (fun p : ℝ × ℂ => 1 + p.2 ^ 2) := by fun_prop
  have ha : Continuous (fun p : ℝ × ℂ => -2 * (p.1 : ℂ)) := by fun_prop
  have hz : Continuous (fun p : ℝ × ℂ => 2 * p.2) := by fun_prop
  exact (continuousOn_complexKernel hs).mul (ha.continuousOn.mul
    ((hb.continuousOn.inv₀ (fun p hp => Complex.slitPlane_ne_zero
      (base_mem_slitPlane (hs p hp)))).mul hz.continuousOn))

/--
@isnad1 id=aestrong.2h4v.s6.0095cf72c12a from=translated src=- shape=af977e2d vocab=c7304107
-/
theorem measurable_weighted_parameter {g a : ℝ → ℝ} {A : ℝ}
    (h : Admissible g a A) {k : ℝ → ℂ} (hk : Continuous k) :
    AEStronglyMeasurable (fun y => (g y : ℂ) * k (a y)) := by
  exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
    h.integrable.aestronglyMeasurable).mul
      (hk.measurable.comp h.measurable).aestronglyMeasurable

/-- Compactness of the bounded exponent interval supplies the dominating constant.
@isnad1 id=integrab.2h4v.s6.b9e6f4fde183 from=translated src=- shape=4fa0c44a vocab=722cecab
-/
theorem integrable_weighted_parameter {g a : ℝ → ℝ} {A : ℝ}
    (h : Admissible g a A) {k : ℝ → ℂ} (hk : Continuous k) :
    Integrable (fun y => (g y : ℂ) * k (a y)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 A) hk.continuousOn
  apply (h.integrable.mul_const M).mono' (measurable_weighted_parameter h hk)
  exact Filter.Eventually.of_forall fun y => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.nonneg y)]
    exact mul_le_mul_of_nonneg_left (hM (a y) ⟨h.exponent_nonneg y, h.exponent_le y⟩)
      (h.nonneg y)

def complexPressure (g a : ℝ → ℝ) (z : ℂ) : ℂ :=
  -(1 / 2 : ℂ) * ∫ y, (g y : ℂ) * complexKernel (a y) z

/--
@isnad1 id=eq.0h2v.s3.6238097d6e36 from=translated src=- shape=09f3ec4c vocab=eea021d8
-/
@[simp] theorem complexKernel_ofReal (a η : ℝ) :
    complexKernel a (η : ℂ) = (kernel a η : ℂ) := by
  have hb : (1 : ℂ) + (η : ℂ) ^ 2 = ((1 + η ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [complexKernel, hb, ← Complex.ofReal_log (by positivity : 0 ≤ 1 + η ^ 2)]
  have he : (-2 * (a : ℂ)) * (Real.log (1 + η ^ 2) : ℂ) =
      ((-2 * a * Real.log (1 + η ^ 2) : ℝ) : ℂ) := by push_cast; ring
  rw [he, ← Complex.ofReal_exp]
  rfl

/--
@isnad1 id=eq.0h3v.s4.a5f7b9283e37 from=translated src=- shape=f6e8d8f8 vocab=ecfb25f3
-/
@[simp] theorem complexPressure_ofReal (g a : ℝ → ℝ) (η : ℝ) :
    complexPressure g a (η : ℂ) = (pressure g a η : ℂ) := by
  unfold complexPressure pressure
  have hi : (∫ y, (g y : ℂ) * complexKernel (a y) (η : ℂ)) =
      ((∫ y, g y * kernel (a y) η : ℝ) : ℂ) := by
    calc
      _ = ∫ y, ((g y * kernel (a y) η : ℝ) : ℂ) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by simp
      _ = _ := integral_ofReal
  rw [hi]
  push_cast
  rfl

/--
@isnad1 id=integrab.1h3v.s6.15572d4d7820 from=translated src=- shape=a2755c8f vocab=6345a98d
-/
theorem integrable_exponent_weight {g a : ℝ → ℝ} {A : ℝ}
    (h : Admissible g a A) : Integrable (fun y => g y * a y) := by
  apply (h.integrable.mul_const A).mono'
    (h.integrable.aestronglyMeasurable.mul h.measurable.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun y => by
    change ‖g y * a y‖ ≤ g y * A
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.nonneg y) (h.exponent_nonneg y))]
    exact mul_le_mul_of_nonneg_left (h.exponent_le y) (h.nonneg y)

/--
@isnad1 id=admissib.1h3v.s5.8993764c1c08 from=translated src=- shape=69678371 vocab=e52ee6a3
-/
theorem exponent_weight_admissible {g a : ℝ → ℝ} {A : ℝ}
    (h : Admissible g a A) : Admissible (fun y => g y * a y) a A where
  cap_nonneg := h.cap_nonneg
  integrable := integrable_exponent_weight h
  nonneg := fun y => mul_nonneg (h.nonneg y) (h.exponent_nonneg y)
  measurable := h.measurable
  exponent_nonneg := h.exponent_nonneg
  exponent_le := h.exponent_le

/--
@isnad1 id=lt.2h3v.s6.d532ef6e330c from=translated src=- shape=c5c6b6ed vocab=b871d734
-/
theorem exponent_mass_pos_of_active {g a : ℝ → ℝ} {A : ℝ}
    (h : Admissible g a A)
    (hactive : 0 < volume {y | 0 < g y ∧ 0 < a y}) :
    0 < ∫ y, g y * a y := by
  apply (integral_pos_iff_support_of_nonneg
    (fun y => mul_nonneg (h.nonneg y) (h.exponent_nonneg y))
    (integrable_exponent_weight h)).mpr
  have heq : Function.support (fun y => g y * a y) = {y | 0 < g y ∧ 0 < a y} := by
    ext y
    simp only [Function.mem_support, mem_ofPred_eq, ne_eq, mul_eq_zero, not_or]
    constructor
    · rintro ⟨hg, ha⟩
      exact ⟨lt_of_le_of_ne (h.nonneg y) (Ne.symm hg),
        lt_of_le_of_ne (h.exponent_nonneg y) (Ne.symm ha)⟩
    · rintro ⟨hg, ha⟩
      exact ⟨ne_of_gt hg, ne_of_gt ha⟩
  rwa [heq]

/--
@isnad1 id=eq.0h2v.s6.583fe70dad61 from=translated src=- shape=543bc0a3 vocab=edf42694
-/
theorem complexKernelDeriv_ofReal (a η : ℝ) :
    complexKernelDeriv a (η : ℂ) =
      ((kernel a η * (-4 * a * η / (1 + η ^ 2)) : ℝ) : ℂ) := by
  rw [complexKernelDeriv, complexKernel_ofReal]
  push_cast
  ring

/--
@isnad1 id=lt.2h4v.s6.4af4514ff251 from=translated src=- shape=2c028db9 vocab=77edf7ec
-/
theorem weighted_kernel_pos {g a : ℝ → ℝ} {A : ℝ}
    (h : Admissible g a A) (hmass : 0 < ∫ y, g y * a y) (η : ℝ) :
    0 < ∫ y, g y * a y * kernel (a y) η := by
  have hp := pressure_le_mass (exponent_weight_admissible h) η
  have hpos := mul_pos (kernel_pos A η) hmass
  dsimp [pressure] at hp
  nlinarith

/-- An arbitrary measurable positive prefix contributes its exact constant-exponent mass.
@isnad1 id=le.3h6v.s6.1261293cd223 from=translated src=- shape=9c02c357 vocab=ca62cbdb
-/
theorem pressure_le_prefix {g a : ℝ → ℝ} {A b : ℝ}
    (h : Admissible g a A) {s : Set ℝ} (hs : MeasurableSet s)
    (ha : ∀ y ∈ s, a y = b) (η : ℝ) :
    pressure g a η ≤ -(1 / 2 : ℝ) * kernel b η * ∫ y in s, g y := by
  have hp := setIntegral_le_integral (s := s) (integrable_kernel h η)
    (Filter.Eventually.of_forall fun y => mul_nonneg (h.nonneg y) (kernel_pos _ _).le)
  have heq : (∫ y in s, g y * kernel (a y) η) = (∫ y in s, g y) * kernel b η := by
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hs] with y hy
    rw [ha y hy]
  rw [heq] at hp
  dsimp [pressure]
  nlinarith

/--
@isnad1 id=le.4h7v.s7.059a9f2e3e8a from=translated src=- shape=020c9470 vocab=ca62cbdb
-/
theorem pressure_le_prefix_mass {g a : ℝ → ℝ} {A b m : ℝ}
    (h : Admissible g a A) {s : Set ℝ} (hs : MeasurableSet s)
    (ha : ∀ y ∈ s, a y = b) (hm : m ≤ ∫ y in s, g y) (η : ℝ) :
    pressure g a η ≤ -(1 / 2 : ℝ) * m * kernel b η := by
  have hp := pressure_le_prefix h hs ha η
  have hk := mul_le_mul_of_nonneg_left hm (kernel_pos b η).le
  nlinarith

/--
@isnad1 id=eq.0h1v.s5.5db2b8e40f30 from=translated src=- shape=9be11817 vocab=d300fd31
-/
theorem kernel_one (η : ℝ) : kernel 1 η = (1 + η ^ 2)⁻¹ ^ 2 := by
  rw [kernel_eq_rpow]
  have hb : 0 ≤ 1 + η ^ 2 := by positivity
  norm_num only [mul_one]
  rw [Real.rpow_neg hb, Real.rpow_two, inv_pow]

/-- The manuscript's ideal prefix has exponent one and mass `5 P²`.
@isnad1 id=le.4h6v.s7.a724d5ceb710 from=translated src=- shape=a711ade6 vocab=5dc10a40
-/
theorem manuscript_prefix_bound {g a : ℝ → ℝ} {A P : ℝ}
    (h : Admissible g a A) {s : Set ℝ} (hs : MeasurableSet s)
    (ha : ∀ y ∈ s, a y = 1) (hm : 5 * P ^ 2 ≤ ∫ y in s, g y) (η : ℝ) :
    pressure g a η ≤ -(5 / 2 : ℝ) * P ^ 2 * ((1 + η ^ 2)⁻¹) ^ 2 := by
  have hp := pressure_le_prefix_mass h hs ha hm η
  rw [kernel_one] at hp
  nlinarith

/-- Exact integral of the ideal clock prefix `P² exp(y/5)`.
@isnad1 id=eq.0h1v.s7.126157c4ebd4 from=translated src=- shape=d1d4d88d vocab=9c9acc0d
-/
theorem ideal_prefix_mass (P : ℝ) :
    (∫ y in Iic (0 : ℝ), P ^ 2 * Real.exp ((1 / 5 : ℝ) * y)) = 5 * P ^ 2 := by
  rw [integral_const_mul, integral_exp_mul_Iic (by norm_num : 0 < (1 / 5 : ℝ))]
  norm_num
  ring

/--
@isnad1 id=eq.1h2v.s7.89ee217572b5 from=translated src=- shape=7ff86cd1 vocab=c81f9832
-/
theorem prefix_mass_eq {g : ℝ → ℝ} {P : ℝ}
    (hg : ∀ y ≤ 0, g y = P ^ 2 * Real.exp ((1 / 5 : ℝ) * y)) :
    (∫ y in Iic (0 : ℝ), g y) = 5 * P ^ 2 := by
  rw [← ideal_prefix_mass P]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
  exact hg y hy

/-- The exact manuscript lower bound, with the prefix integral evaluated.
@isnad1 id=le.3h5v.s7.243d7565a57d from=translated src=- shape=73f0fa79 vocab=080bf2ed
-/
theorem pressure_le_of_ideal_prefix {g a : ℝ → ℝ} {A P : ℝ}
    (h : Admissible g a A)
    (hg : ∀ y ≤ 0, g y = P ^ 2 * Real.exp ((1 / 5 : ℝ) * y))
    (ha : ∀ y ≤ 0, a y = 1) (η : ℝ) :
    pressure g a η ≤ -(5 / 2 : ℝ) * P ^ 2 * ((1 + η ^ 2)⁻¹) ^ 2 := by
  exact manuscript_prefix_bound h measurableSet_Iic ha (prefix_mass_eq hg).ge η

/--
@isnad1 id=lt.4h4v.s7.ddef9b466a26 from=translated src=- shape=92783b72 vocab=0d62c81b
-/
theorem exponent_mass_pos_of_ideal_prefix {g a : ℝ → ℝ} {A P : ℝ}
    (h : Admissible g a A) (hP : 0 < P)
    (hg : ∀ y ≤ 0, g y = P ^ 2 * Real.exp ((1 / 5 : ℝ) * y))
    (ha : ∀ y ≤ 0, a y = 1) : 0 < ∫ y, g y * a y := by
  have hp := setIntegral_le_integral (s := Iic (0 : ℝ)) (integrable_exponent_weight h)
    (Filter.Eventually.of_forall fun y => mul_nonneg (h.nonneg y) (h.exponent_nonneg y))
  have heq : (∫ y in Iic (0 : ℝ), g y * a y) = 5 * P ^ 2 := by
    rw [← prefix_mass_eq hg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    rw [ha y hy, mul_one]
  rw [heq] at hp
  exact lt_of_lt_of_le (by positivity) hp

/--
@isnad1 id=lt.4h5v.s7.a2eff81b1656 from=translated src=- shape=a08e5bd8 vocab=fe47ab1b
-/
theorem pressure_neg_of_ideal_prefix {g a : ℝ → ℝ} {A P : ℝ}
    (h : Admissible g a A) (hP : 0 < P)
    (hg : ∀ y ≤ 0, g y = P ^ 2 * Real.exp ((1 / 5 : ℝ) * y))
    (ha : ∀ y ≤ 0, a y = 1) (η : ℝ) : pressure g a η < 0 := by
  apply lt_of_le_of_lt (pressure_le_of_ideal_prefix h hg ha η)
  have hb : 0 < ((1 + η ^ 2)⁻¹) ^ 2 := by positivity
  have hneg : -(5 / 2 : ℝ) * P ^ 2 < 0 := mul_neg_of_neg_of_pos (by norm_num) (by positivity)
  exact mul_neg_of_neg_of_pos hneg hb

end NavierStokes.PressureDatum
