import Tengoku.NavierStokesEuler.NavierStokes.DiophantineGraph
import Tengoku.Seed.Analysis.Calculus.SmoothSeries
import Tengoku.Seed.Analysis.SpecialFunctions.ExpDeriv
import Tengoku.Seed.Analysis.Fourier.AddCircle
import Tengoku.Seed.MeasureTheory.Integral.Prod
import Tengoku.Seed.MeasureTheory.Integral.DominatedConvergence

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Smooth Fourier series and directional inversion on the two-dimensional torus

We work on the universal cover `ℝ × ℝ`, with frequencies in `ℤ × ℤ`.
Rapid coefficients have summable polynomially weighted norms of every order.
-/

noncomputable section

namespace NavierStokes.TorusInverse

open scoped BigOperators Topology ContDiff

abbrev Frequency := ℤ × ℤ
abbrev Plane := ℝ × ℝ

def weight (k : Frequency) : ℝ := 1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|

/--
@isnad1 id=lt.0h1v.s3.675f31738937 from=translated src=- shape=b9369acb vocab=e4141573
-/
theorem weight_pos (k : Frequency) : 0 < weight k := by
  unfold weight
  positivity

/-- Polynomially weighted absolute summability of every order.-/
def Rapid (a : Frequency → ℂ) : Prop :=
  ∀ p : ℕ, Summable (fun k => weight k ^ p * ‖a k‖)

/--
@isnad1 id=summable.1h1v.s4.5b4670ca6527 from=translated src=- shape=664ae3b2 vocab=62cc4e84
-/
theorem Rapid.summable_norm {a : Frequency → ℂ} (ha : Rapid a) :
    Summable (fun k => ‖a k‖) := by
  simpa using ha 0

/--
@isnad1 id=rapid.2h3v.s5.3f089398dbfe from=translated src=- shape=2d22426b vocab=5004a05f
-/
theorem Rapid.mul_linear {a b : Frequency → ℂ} (ha : Rapid a) (C : ℝ)
    (hb : ∀ k, ‖b k‖ ≤ C * weight k) : Rapid (fun k => b k * a k) := by
  intro p
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (weight_pos k).le _) (norm_nonneg _)) _
    ((ha (p + 1)).mul_left C)
  intro k
  calc
    weight k ^ p * ‖b k * a k‖ = weight k ^ p * (‖b k‖ * ‖a k‖) := by rw [norm_mul]
    _ ≤ weight k ^ p * ((C * weight k) * ‖a k‖) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (weight_pos k).le _)
      exact mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _)
    _ = C * (weight k ^ (p + 1) * ‖a k‖) := by rw [pow_succ]; ring

def omega : ℂ := 2 * Real.pi * Complex.I

def freqX (k : Frequency) : ℂ := omega * (k.1 : ℂ)
def freqY (k : Frequency) : ℂ := omega * (k.2 : ℂ)

def dx : Plane →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
def dy : Plane →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ

def derivX (a : Frequency → ℂ) (k : Frequency) : ℂ := freqX k * a k
def derivY (a : Frequency → ℂ) (k : Frequency) : ℂ := freqY k * a k

/--
@isnad1 id=le.0h1v.s4.60a830c63a2e from=translated src=- shape=d9f6a7ea vocab=cfba7f6a
-/
theorem norm_freqX_le (k : Frequency) : ‖freqX k‖ ≤ ‖omega‖ * weight k := by
  rw [freqX, norm_mul, Complex.norm_intCast]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold weight
  have := abs_nonneg (k.2 : ℝ)
  linarith

/--
@isnad1 id=le.0h1v.s4.4a900293bdbb from=translated src=- shape=d9f6a7ea vocab=e0799d82
-/
theorem norm_freqY_le (k : Frequency) : ‖freqY k‖ ≤ ‖omega‖ * weight k := by
  rw [freqY, norm_mul, Complex.norm_intCast]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold weight
  have := abs_nonneg (k.1 : ℝ)
  linarith

/--
@isnad1 id=rapid.1h1v.s3.509eaff0df7f from=translated src=- shape=b6154235 vocab=f7584baf
-/
theorem Rapid.derivX {a : Frequency → ℂ} (ha : Rapid a) : Rapid (derivX a) :=
  ha.mul_linear ‖omega‖ norm_freqX_le

/--
@isnad1 id=rapid.1h1v.s3.c56e6c92267b from=translated src=- shape=b6154235 vocab=d6b62f1e
-/
theorem Rapid.derivY {a : Frequency → ℂ} (ha : Rapid a) : Rapid (derivY a) :=
  ha.mul_linear ‖omega‖ norm_freqY_le

inductive Direction
  | radial
  | temporal
  deriving DecidableEq

def vector : Direction → Plane
  | .radial => (1, 1 - Real.sqrt 2)
  | .temporal => (Real.sqrt 2 - 1, 1)

def symbol : Direction → Frequency → ℝ
  | .radial, k => DiophantineGraph.radialSymbol k.1 k.2
  | .temporal, k => DiophantineGraph.timeSymbol k.1 k.2

/--
@isnad1 id=or.1h1v.s5.9a8c2dfe4e5d from=translated src=- shape=c53da899 vocab=4f6730d0
-/
theorem pair_nonzero {k : Frequency} (hk : k ≠ 0) : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
  by_cases h₁ : k.1 = 0
  · right
    intro h₂
    exact hk (Prod.ext h₁ h₂)
  · exact Or.inl h₁

/--
@isnad1 id=eq.0h2v.s5.7119e0265a10 from=translated src=- shape=f0672143 vocab=09e2c257
-/
theorem symbol_formula (d : Direction) (k : Frequency) :
    symbol d k = (k.1 : ℝ) * (vector d).1 + (k.2 : ℝ) * (vector d).2 := by
  cases d <;> simp only [symbol, vector, DiophantineGraph.radialSymbol_formula,
    DiophantineGraph.timeSymbol_formula] <;> ring

/--
@isnad1 id=ne.1h2v.s5.363c0e329c0c from=translated src=- shape=01861076 vocab=a6bb2d0f
-/
theorem symbol_ne_zero (d : Direction) {k : Frequency} (hk : k ≠ 0) : symbol d k ≠ 0 := by
  cases d
  · exact DiophantineGraph.radialSymbol_ne_zero k.1 k.2 (pair_nonzero hk)
  · exact DiophantineGraph.timeSymbol_ne_zero k.1 k.2 (pair_nonzero hk)

/--
@isnad1 id=le.0h1v.s4.7e8b7a946fc7 from=translated src=- shape=6551cedc vocab=e708029c
-/
theorem length_le_weight (k : Frequency) :
    1 + DiophantineGraph.frequencyLength k.1 k.2 ≤ weight k := by
  have hs := DiophantineGraph.frequencyLength_nonneg k.1 k.2
  have hsq : DiophantineGraph.frequencyLength k.1 k.2 ^ 2 =
      (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
  have ht : DiophantineGraph.frequencyLength k.1 k.2 ≤
      |(k.1 : ℝ)| + |(k.2 : ℝ)| := by
    apply (sq_le_sq₀ hs (by positivity)).mp
    rw [hsq]
    nlinarith [sq_abs (k.1 : ℝ), sq_abs (k.2 : ℝ),
      mul_nonneg (abs_nonneg (k.1 : ℝ)) (abs_nonneg (k.2 : ℝ))]
  unfold weight
  linarith

/--
@isnad1 id=le.1h2v.s6.2951bb585c6c from=translated src=- shape=62b60eb5 vocab=7346435d
-/
theorem reciprocal_symbol_bound (d : Direction) {k : Frequency} (hk : k ≠ 0) :
    |1 / symbol d k| ≤ 6 * weight k := by
  have hb : |1 / symbol d k| ≤
      6 * (1 + DiophantineGraph.frequencyLength k.1 k.2) := by
    cases d
    · exact DiophantineGraph.radial_reciprocal_bound k.1 k.2 (pair_nonzero hk)
    · exact DiophantineGraph.time_reciprocal_bound k.1 k.2 (pair_nonzero hk)
  exact hb.trans (mul_le_mul_of_nonneg_left (length_le_weight k) (by norm_num))

/--
@isnad1 id=ne.0h0v.s3.ece25d44e03e from=translated src=- shape=ffdda526 vocab=eb91d4d2
-/
theorem omega_ne_zero : omega ≠ 0 := by
  unfold omega
  exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

def multiplier (d : Direction) (k : Frequency) : ℂ := (omega * (symbol d k : ℂ))⁻¹
def inverseCoeff (d : Direction) (a : Frequency → ℂ) (k : Frequency) : ℂ :=
  multiplier d k * a k

/--
@isnad1 id=eq.0h1v.s4.7cd1a5f85395 from=translated src=- shape=59ae2d96 vocab=a6bb2d0f
-/
@[simp] theorem symbol_zero (d : Direction) : symbol d 0 = 0 := by
  cases d <;> simp [symbol, DiophantineGraph.radialSymbol,
    DiophantineGraph.timeSymbol, DiophantineGraph.quadraticForm]

/--
@isnad1 id=eq.0h2v.s5.59d24f506a28 from=translated src=- shape=52603019 vocab=2834bd00
-/
@[simp] theorem inverseCoeff_zero (d : Direction) (a : Frequency → ℂ) :
    inverseCoeff d a 0 = 0 := by
  simp [inverseCoeff, multiplier]

/--
@isnad1 id=le.0h2v.s5.512b54b95744 from=translated src=- shape=e557369b vocab=d4c354aa
-/
theorem norm_multiplier_le (d : Direction) (k : Frequency) :
    ‖multiplier d k‖ ≤ (6 * ‖omega⁻¹‖) * weight k := by
  by_cases hk : k = 0
  · subst k
    simp only [multiplier, symbol_zero, Complex.ofReal_zero, mul_zero, inv_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (weight_pos _).le
  · have h := reciprocal_symbol_bound d hk
    calc
      ‖multiplier d k‖ = ‖omega⁻¹‖ * |1 / symbol d k| := by
        simp [multiplier, Complex.norm_real, Real.norm_eq_abs,
          abs_inv, one_div, mul_inv_rev, mul_comm]
      _ ≤ ‖omega⁻¹‖ * (6 * weight k) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = _ := by ring

/--
@isnad1 id=rapid.1h2v.s3.0795b60a592b from=translated src=- shape=b7d05ace vocab=72c1a06e
-/
theorem Rapid.inverseCoeff {a : Frequency → ℂ} (ha : Rapid a) (d : Direction) :
    Rapid (inverseCoeff d a) := ha.mul_linear (6 * ‖omega⁻¹‖) (norm_multiplier_le d)

/-- The coefficient estimate loses one polynomial frequency weight.
@isnad1 id=le.0h4v.s6.14d1f2f022cb from=translated src=- shape=a05b6edc vocab=0f2fdcb0
-/
theorem inverseCoeff_weighted_bound (d : Direction) (a : Frequency → ℂ)
    (p : ℕ) (k : Frequency) :
    weight k ^ p * ‖inverseCoeff d a k‖ ≤
      (6 * ‖omega⁻¹‖) * (weight k ^ (p + 1) * ‖a k‖) := by
  unfold inverseCoeff
  rw [norm_mul]
  calc
    weight k ^ p * (‖multiplier d k‖ * ‖a k‖) ≤
        weight k ^ p * (((6 * ‖omega⁻¹‖) * weight k) * ‖a k‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (norm_multiplier_le d k) (norm_nonneg _))
        (pow_nonneg (weight_pos k).le p)
    _ = _ := by rw [pow_succ]; ring

/--
@isnad1 id=eq.1h3v.s6.f9dcea30e31a from=translated src=- shape=0c197c95 vocab=71ee565d
-/
theorem coefficient_cancel (d : Direction) {a : Frequency → ℂ} (hzero : a 0 = 0)
    (k : Frequency) : omega * (symbol d k : ℂ) * inverseCoeff d a k = a k := by
  by_cases hk : k = 0
  · simp [hk, hzero]
  · have hd : omega * (symbol d k : ℂ) ≠ 0 :=
      mul_ne_zero omega_ne_zero (Complex.ofReal_ne_zero.mpr (symbol_ne_zero d hk))
    change (omega * (symbol d k : ℂ)) * ((omega * (symbol d k : ℂ))⁻¹ * a k) = a k
    rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]

/-! ## Descent to the torus and actual Haar means -/

open MeasureTheory
local instance : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩

abbrev Torus := UnitAddCircle × UnitAddCircle

def torusMeasure : Measure Torus :=
  (AddCircle.haarAddCircle : Measure UnitAddCircle).prod AddCircle.haarAddCircle

instance : IsProbabilityMeasure torusMeasure := by
  unfold torusMeasure
  infer_instance

def torusMode (k : Frequency) : C(Torus, ℂ) where
  toFun z := AddCircle.fourier k.1 z.1 * AddCircle.fourier k.2 z.2
  continuous_toFun := ((AddCircle.fourier k.1).continuous.comp continuous_fst).mul
    ((AddCircle.fourier k.2).continuous.comp continuous_snd)

/--
@isnad1 id=eq.0h2v.s7.be13ad57515d from=translated src=- shape=0db9eb06 vocab=b328abec
-/
theorem norm_torusMode (k : Frequency) (z : Torus) : ‖torusMode k z‖ = 1 := by
  simp [torusMode, AddCircle.fourier_apply, Circle.norm_coe]

def torusSeries (a : Frequency → ℂ) (z : Torus) : ℂ := ∑' k, a k * torusMode k z

/--
@isnad1 id=eq.0h1v.s7.32e70e6043b4 from=translated src=- shape=9b9a1b2b vocab=d40951a0
-/
theorem circle_int_eq_zero (m : ℤ) : (((m : ℝ) : UnitAddCircle)) = 0 := by
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  exact ⟨m, by simp⟩

/--
@isnad1 id=continuo.1h1v.s6.3b206e891b90 from=translated src=- shape=0540daae vocab=06417efa
-/
theorem continuous_torusSeries {a : Frequency → ℂ} (ha : Rapid a) :
    Continuous (torusSeries a) := by
  apply continuous_tsum (fun k => continuous_const.fun_mul (torusMode k).continuous) ha.summable_norm
  intro k z
  simp only [norm_mul, norm_torusMode, mul_one, le_refl]

/--
@isnad1 id=eq.0h1v.s7.5329dece8378 from=translated src=- shape=251f47d1 vocab=2b7bca18
-/
theorem integral_fourier (n : ℤ) :
    (∫ z : UnitAddCircle, AddCircle.fourier n z ∂AddCircle.haarAddCircle) =
      if n = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (AddCircle.orthonormal_fourier (T := (1 : ℝ)))) 0 n
  rw [ContinuousMap.inner_toLp] at h
  simpa [AddCircle.fourier_zero, eq_comm] using h

/--
@isnad1 id=eq.0h1v.s7.b05a4058fc52 from=translated src=- shape=79a6e711 vocab=344181e8
-/
theorem integral_torusMode (k : Frequency) :
    (∫ z, torusMode k z ∂torusMeasure) = if k = 0 then 1 else 0 := by
  change (∫ z : Torus, AddCircle.fourier k.1 z.1 * AddCircle.fourier k.2 z.2
    ∂(AddCircle.haarAddCircle : Measure UnitAddCircle).prod AddCircle.haarAddCircle) = _
  rw [integral_prod_mul, integral_fourier, integral_fourier]
  by_cases h₁ : k.1 = 0 <;> by_cases h₂ : k.2 = 0 <;>
    simp [h₁, h₂, Prod.ext_iff]

/--
@isnad1 id=integrab.0h2v.s7.80c4ffdf05c0 from=translated src=- shape=1159867d vocab=1da158c1
-/
theorem integrable_torusTerm (a : Frequency → ℂ) (k : Frequency) :
    Integrable (fun z => a k * torusMode k z) torusMeasure := by
  apply (integrable_const (‖a k‖ : ℝ)).mono'
    (continuous_const.fun_mul (torusMode k).continuous).aestronglyMeasurable
  filter_upwards with z
  simp only [norm_mul, norm_torusMode, mul_one, le_refl]

/-- The zeroth coefficient equals the actual normalized Haar integral.
@isnad1 id=eq.1h1v.s6.5ed4eee67f04 from=translated src=- shape=d05a84fa vocab=5429b6ef
-/
theorem integral_torusSeries {a : Frequency → ℂ} (ha : Rapid a) :
    (∫ z, torusSeries a z ∂torusMeasure) = a 0 := by
  have hsum : Summable (fun k => ∫ z, ‖a k * torusMode k z‖ ∂torusMeasure) := by
    simpa only [norm_mul, norm_torusMode, mul_one, integral_const,
      probReal_univ, one_smul] using ha.summable_norm
  unfold torusSeries
  rw [← integral_tsum_of_summable_integral_norm (integrable_torusTerm a) hsum]
  simp only [integral_const_mul, integral_torusMode]
  simp only [mul_ite, mul_one, mul_zero]
  rw [tsum_eq_single (0 : Frequency) (fun i hi => by simp [hi])]
  simp

/-- Weighted absolute Fourier coefficient seminorm.-/
def coeffSeminorm (p : ℕ) (a : Frequency → ℂ) : ℝ :=
  ∑' k, weight k ^ p * ‖a k‖

/--
@isnad1 id=le.1h3v.s5.ea509040ccdf from=translated src=- shape=b63fa775 vocab=e90441a3
-/
theorem inverseCoeff_seminorm_le (d : Direction) {a : Frequency → ℂ}
    (ha : Rapid a) (p : ℕ) :
    coeffSeminorm p (inverseCoeff d a) ≤ (6 * ‖omega⁻¹‖) * coeffSeminorm (p + 1) a := by
  have h := (ha.inverseCoeff d p).tsum_le_tsum (inverseCoeff_weighted_bound d a p)
    ((ha (p + 1)).mul_left (6 * ‖omega⁻¹‖))
  simpa only [coeffSeminorm, tsum_mul_left] using h

def coordinateCoeff (j : Bool) (a : Frequency → ℂ) : Frequency → ℂ :=
  if j then derivY a else derivX a

def coordinatePartial (j : Bool) (f : Plane → ℂ) (x : Plane) : ℂ :=
  fderiv ℝ f x (if j then (0, 1) else (1, 0))

def coefficientWord : List Bool → (Frequency → ℂ) → Frequency → ℂ
  | [], a => a
  | j :: js, a => coordinateCoeff j (coefficientWord js a)

def derivativeWord : List Bool → (Plane → ℂ) → Plane → ℂ
  | [], f => f
  | j :: js, f => coordinatePartial j (derivativeWord js f)

/--
@isnad1 id=rapid.1h2v.s3.ed9e63e1cf61 from=translated src=- shape=b7d05ace vocab=b531d128
-/
theorem Rapid.coordinateCoeff {a : Frequency → ℂ} (ha : Rapid a) (j : Bool) :
    Rapid (coordinateCoeff j a) := by
  cases j
  · exact ha.derivX
  · exact ha.derivY

/--
@isnad1 id=rapid.1h2v.s3.9e8f492f7d2c from=translated src=- shape=bfe2fbc8 vocab=443734fe
-/
theorem Rapid.coefficientWord {a : Frequency → ℂ} (ha : Rapid a) (w : List Bool) :
    Rapid (coefficientWord w a) := by
  induction w with
  | nil => exact ha
  | cons j js ih => exact ih.coordinateCoeff j

/--
@isnad1 id=le.0h3v.s5.256ea7510466 from=translated src=- shape=9945e4e2 vocab=3bccdd56
-/
theorem norm_coordinateCoeff_le (j : Bool) (a : Frequency → ℂ) (k : Frequency) :
    ‖coordinateCoeff j a k‖ ≤ (‖omega‖ * weight k) * ‖a k‖ := by
  cases j
  · exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (norm_freqX_le k) (norm_nonneg _))
  · exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (norm_freqY_le k) (norm_nonneg _))

/--
@isnad1 id=le.0h3v.s5.b1f493118806 from=translated src=- shape=9958b51c vocab=e1ad4a0d
-/
theorem norm_coefficientWord_le (w : List Bool) (a : Frequency → ℂ) (k : Frequency) :
    ‖coefficientWord w a k‖ ≤ (‖omega‖ * weight k) ^ w.length * ‖a k‖ := by
  induction w with
  | nil => simp [coefficientWord]
  | cons j js ih =>
    calc
      ‖coefficientWord (j :: js) a k‖ ≤
          (‖omega‖ * weight k) * ‖coefficientWord js a k‖ := norm_coordinateCoeff_le _ _ _
      _ ≤ (‖omega‖ * weight k) * ((‖omega‖ * weight k) ^ js.length * ‖a k‖) :=
        mul_le_mul_of_nonneg_left ih (mul_nonneg (norm_nonneg _) (weight_pos k).le)
      _ = _ := by simp only [List.length_cons, pow_succ]; ring

/-! ## Parameters and support -/

/-- The constructed directional inverse has zero normalized Haar mean.
@isnad1 id=eq.1h2v.s6.5a6661bbb27c from=translated src=- shape=839cb4b3 vocab=1df5c543
-/
theorem inverse_zero_mean (d : Direction) {a : Frequency → ℂ} (ha : Rapid a) :
    (∫ z, torusSeries (inverseCoeff d a) z ∂torusMeasure) = 0 := by
  rw [integral_torusSeries (ha.inverseCoeff d), inverseCoeff_zero]

end NavierStokes.TorusInverse
