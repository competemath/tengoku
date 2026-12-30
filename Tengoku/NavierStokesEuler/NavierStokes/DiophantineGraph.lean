import Tengoku.Seed.NumberTheory.Real.Irrational
import Tengoku.Seed.Tactic.FieldSimp
import Tengoku.Seed.Tactic.Linarith
import Tengoku.Seed.Tactic.NormNum
import Tengoku.Seed.Tactic.Positivity
import Tengoku.Seed.Tactic.Ring

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Diophantine bounds for the manuscript's graph directions

For every nonzero integer frequency `(m,n)`, the directions
`v_r = (1, 1 - sqrt 2)` and `v_t = (sqrt 2 - 1, 1)` have symbols bounded
below by `(1/6)/(1 + sqrt (m^2+n^2))`. The proof multiplies each quadratic
integer by its conjugate, proves that the resulting integer is nonzero using
irrationality of `sqrt 2`, and bounds the conjugate explicitly.
-/

noncomputable section

namespace NavierStokes.DiophantineGraph

def quadraticForm (p q : ℤ) : ℝ := (p : ℝ) + Real.sqrt 2 * (q : ℝ)

def integerNorm (p q : ℤ) : ℤ := p ^ 2 - 2 * q ^ 2

/--
@isnad1 id=eq.0h0v.s5.cf4d3864bf7d from=translated src=- shape=424e5f08 vocab=2d61703d
-/
theorem sqrt_two_square : (Real.sqrt 2) ^ 2 = (2 : ℝ) :=
  Real.sq_sqrt (by norm_num)

/--
@isnad1 id=le.0h0v.s4.5a7d98024410 from=translated src=- shape=3c26ae4f vocab=75e1f5d6
-/
theorem sqrt_two_le_two : Real.sqrt 2 ≤ (2 : ℝ) := by
  nlinarith [sqrt_two_square, Real.sqrt_nonneg (2 : ℝ)]

/--
@isnad1 id=ne.1h2v.s5.46a2a133e17d from=translated src=- shape=100f4671 vocab=a7fa2de0
-/
theorem quadraticForm_ne_zero (p q : ℤ) (hpq : p ≠ 0 ∨ q ≠ 0) :
    quadraticForm p q ≠ 0 := by
  by_cases hq : q = 0
  · have hp : p ≠ 0 := hpq.resolve_right (not_not.mpr hq)
    simpa [quadraticForm, hq] using hp
  · exact ((irrational_sqrt_two.mul_intCast hq).intCast_add p).ne_zero

/--
@isnad1 id=eq.0h2v.s4.b5ac3fe03249 from=translated src=- shape=1cade4f9 vocab=2f8891c9
-/
theorem conjugate_product (p q : ℤ) :
    quadraticForm p q * quadraticForm p (-q) = (integerNorm p q : ℝ) := by
  simp only [quadraticForm, integerNorm, Int.cast_neg, Int.cast_sub,
    Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
  nlinarith [congrArg (fun x : ℝ => x * (q : ℝ) ^ 2) sqrt_two_square]

/--
@isnad1 id=ne.1h2v.s5.f0e2e02b913a from=translated src=- shape=31a09a72 vocab=1304586a
-/
theorem integerNorm_ne_zero (p q : ℤ) (hpq : p ≠ 0 ∨ q ≠ 0) :
    integerNorm p q ≠ 0 := by
  have hconj : p ≠ 0 ∨ -q ≠ 0 := by
    rcases hpq with hp | hq
    · exact Or.inl hp
    · exact Or.inr (neg_ne_zero.mpr hq)
  have hprod := mul_ne_zero (quadraticForm_ne_zero p q hpq)
    (quadraticForm_ne_zero p (-q) hconj)
  intro hz
  apply hprod
  rw [conjugate_product, hz, Int.cast_zero]

/-- The nonzero algebraic norm is an integer, so its absolute value is at least one.
@isnad1 id=le.1h2v.s5.3acef7d44f4e from=translated src=- shape=078d5946 vocab=d8f909ed
-/
theorem conjugate_product_lower (p q : ℤ) (hpq : p ≠ 0 ∨ q ≠ 0) :
    1 ≤ |quadraticForm p q| * |quadraticForm p (-q)| := by
  have hi : (1 : ℤ) ≤ |integerNorm p q| :=
    Int.add_one_le_iff.mpr (abs_pos.mpr (integerNorm_ne_zero p q hpq))
  have hr : (1 : ℝ) ≤ |(integerNorm p q : ℝ)| := by exact_mod_cast hi
  rw [← conjugate_product, abs_mul] at hr
  exact hr

def radialSymbol (m n : ℤ) : ℝ := quadraticForm (m + n) (-n)

def timeSymbol (m n : ℤ) : ℝ := quadraticForm (n - m) m

def radialConjugate (m n : ℤ) : ℝ := quadraticForm (m + n) n

def timeConjugate (m n : ℤ) : ℝ := quadraticForm (n - m) (-m)

/--
@isnad1 id=eq.0h2v.s5.43f455b962ff from=translated src=- shape=a3f75dba vocab=f691c610
-/
theorem radialSymbol_formula (m n : ℤ) :
    radialSymbol m n = (m : ℝ) + (1 - Real.sqrt 2) * (n : ℝ) := by
  simp only [radialSymbol, quadraticForm, Int.cast_add, Int.cast_neg]
  ring

/--
@isnad1 id=eq.0h2v.s5.07dab90531c9 from=translated src=- shape=3977c9ff vocab=058546ea
-/
theorem timeSymbol_formula (m n : ℤ) :
    timeSymbol m n = (Real.sqrt 2 - 1) * (m : ℝ) + (n : ℝ) := by
  simp only [timeSymbol, quadraticForm, Int.cast_sub]
  ring

/--
@isnad1 id=eq.0h2v.s5.f35f066da1d3 from=translated src=- shape=6fb8678c vocab=fce900fd
-/
theorem radialConjugate_formula (m n : ℤ) :
    radialConjugate m n = (m : ℝ) + (1 + Real.sqrt 2) * (n : ℝ) := by
  simp only [radialConjugate, quadraticForm, Int.cast_add]
  ring

/--
@isnad1 id=eq.0h2v.s5.7c2aedae6309 from=translated src=- shape=abc4e637 vocab=33f0d7f8
-/
theorem timeConjugate_formula (m n : ℤ) :
    timeConjugate m n = (n : ℝ) - (1 + Real.sqrt 2) * (m : ℝ) := by
  simp only [timeConjugate, quadraticForm, Int.cast_sub, Int.cast_neg]
  ring

/--
@isnad1 id=le.1h2v.s5.bef7a56bf7bd from=translated src=- shape=9cd949f9 vocab=a9337f54
-/
theorem radial_product_lower (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    1 ≤ |radialSymbol m n| * |radialConjugate m n| := by
  have hpq : m + n ≠ 0 ∨ -n ≠ 0 := by
    by_cases hn : n = 0
    · left
      simpa [hn] using hmn.resolve_right (not_not.mpr hn)
    · exact Or.inr (neg_ne_zero.mpr hn)
  simpa only [radialSymbol, radialConjugate, neg_neg] using
    conjugate_product_lower (m + n) (-n) hpq

/--
@isnad1 id=le.1h2v.s5.d78178001520 from=translated src=- shape=9cd949f9 vocab=3a8be822
-/
theorem time_product_lower (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    1 ≤ |timeSymbol m n| * |timeConjugate m n| := by
  have hpq : n - m ≠ 0 ∨ m ≠ 0 := by
    by_cases hm : m = 0
    · left
      simpa [hm] using hmn.resolve_left (not_not.mpr hm)
    · exact Or.inr hm
  exact conjugate_product_lower (n - m) m hpq

def frequencyL1 (m n : ℤ) : ℝ := |(m : ℝ)| + |(n : ℝ)|

/-- This is the usual Euclidean length of the integer frequency.-/
def frequencyLength (m n : ℤ) : ℝ := Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)

/--
@isnad1 id=le.0h2v.s4.3379c5366282 from=translated src=- shape=5ffe46ab vocab=250affa5
-/
theorem frequencyL1_nonneg (m n : ℤ) : 0 ≤ frequencyL1 m n := by
  unfold frequencyL1
  positivity

/--
@isnad1 id=le.0h2v.s4.ec3c4bf74ff2 from=translated src=- shape=5ffe46ab vocab=6895173f
-/
theorem frequencyLength_nonneg (m n : ℤ) : 0 ≤ frequencyLength m n :=
  Real.sqrt_nonneg _

/--
@isnad1 id=le.0h2v.s5.ad66e08ed399 from=translated src=- shape=4ba8bac3 vocab=a0410808
-/
theorem radialConjugate_upper (m n : ℤ) :
    |radialConjugate m n| ≤ 3 * frequencyL1 m n := by
  rw [radialConjugate_formula]
  calc
    |(m : ℝ) + (1 + Real.sqrt 2) * (n : ℝ)| ≤
        |(m : ℝ)| + |(1 + Real.sqrt 2) * (n : ℝ)| := abs_add_le _ _
    _ = |(m : ℝ)| + (1 + Real.sqrt 2) * |(n : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + Real.sqrt 2)]
    _ ≤ 3 * frequencyL1 m n := by
      unfold frequencyL1
      nlinarith [mul_le_mul_of_nonneg_right sqrt_two_le_two (abs_nonneg (n : ℝ)),
        abs_nonneg (m : ℝ)]

/--
@isnad1 id=le.0h2v.s5.d12d616ef709 from=translated src=- shape=4ba8bac3 vocab=b49a4fdb
-/
theorem timeConjugate_upper (m n : ℤ) :
    |timeConjugate m n| ≤ 3 * frequencyL1 m n := by
  rw [timeConjugate_formula]
  calc
    |(n : ℝ) - (1 + Real.sqrt 2) * (m : ℝ)| ≤
        |(n : ℝ)| + |(1 + Real.sqrt 2) * (m : ℝ)| := abs_sub _ _
    _ = |(n : ℝ)| + (1 + Real.sqrt 2) * |(m : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + Real.sqrt 2)]
    _ ≤ 3 * frequencyL1 m n := by
      unfold frequencyL1
      nlinarith [mul_le_mul_of_nonneg_right sqrt_two_le_two (abs_nonneg (m : ℝ)),
        abs_nonneg (n : ℝ)]

/--
@isnad1 id=le.0h2v.s4.f6cb9c5825cf from=translated src=- shape=019f50d6 vocab=2431e18d
-/
theorem frequencyL1_le_twice_length (m n : ℤ) :
    frequencyL1 m n ≤ 2 * frequencyLength m n := by
  have hs : frequencyLength m n ^ 2 = (m : ℝ) ^ 2 + (n : ℝ) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hm : |(m : ℝ)| ≤ frequencyLength m n := by
    apply (sq_le_sq₀ (abs_nonneg _) (frequencyLength_nonneg m n)).mp
    rw [sq_abs, hs]
    nlinarith [sq_nonneg (n : ℝ)]
  have hn : |(n : ℝ)| ≤ frequencyLength m n := by
    apply (sq_le_sq₀ (abs_nonneg _) (frequencyLength_nonneg m n)).mp
    rw [sq_abs, hs]
    nlinarith [sq_nonneg (m : ℝ)]
  unfold frequencyL1
  linarith

/--
@isnad1 id=le.3h3v.s6.9b531daf7a9c from=translated src=- shape=d5ecae9b vocab=3fd12985
-/
theorem lower_of_conjugate_bound {a b D : ℝ} (hprod : 1 ≤ |a| * |b|)
    (hD : 0 < D) (hb : |b| ≤ D) : 1 / D ≤ |a| := by
  apply (div_le_iff₀ hD).mpr
  exact hprod.trans (mul_le_mul_of_nonneg_left hb (abs_nonneg a))

/-- Explicit Diophantine bound for `v_r = (1,1-sqrt 2)` in the L1 length.
@isnad1 id=le.1h2v.s6.0f37de9b9b1c from=translated src=- shape=78c5d046 vocab=d2197840
-/
theorem radial_diophantine_l1 (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    (1 / 3 : ℝ) / (1 + frequencyL1 m n) ≤ |radialSymbol m n| := by
  rw [div_div]
  apply lower_of_conjugate_bound (radial_product_lower m n hmn)
  · have := frequencyL1_nonneg m n
    positivity
  · have := radialConjugate_upper m n
    linarith

/-- Explicit Diophantine bound for `v_t = (sqrt 2-1,1)` in the L1 length.
@isnad1 id=le.1h2v.s6.1cc05ed824c9 from=translated src=- shape=78c5d046 vocab=33af1afc
-/
theorem time_diophantine_l1 (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    (1 / 3 : ℝ) / (1 + frequencyL1 m n) ≤ |timeSymbol m n| := by
  rw [div_div]
  apply lower_of_conjugate_bound (time_product_lower m n hmn)
  · have := frequencyL1_nonneg m n
    positivity
  · have := timeConjugate_upper m n
    linarith

/-- The manuscript's estimate with an explicit constant and Euclidean length.
@isnad1 id=le.1h2v.s6.86b8bdeb710c from=translated src=- shape=78c5d046 vocab=c1f5e7dd
-/
theorem radial_diophantine (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    (1 / 6 : ℝ) / (1 + frequencyLength m n) ≤ |radialSymbol m n| := by
  rw [div_div]
  apply lower_of_conjugate_bound (radial_product_lower m n hmn)
  · have := frequencyLength_nonneg m n
    positivity
  · have := radialConjugate_upper m n
    have := frequencyL1_le_twice_length m n
    linarith

/-- The manuscript's estimate for the second graph direction.
@isnad1 id=le.1h2v.s6.890cb6e3304d from=translated src=- shape=78c5d046 vocab=d4cfe90a
-/
theorem time_diophantine (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    (1 / 6 : ℝ) / (1 + frequencyLength m n) ≤ |timeSymbol m n| := by
  rw [div_div]
  apply lower_of_conjugate_bound (time_product_lower m n hmn)
  · have := frequencyLength_nonneg m n
    positivity
  · have := timeConjugate_upper m n
    have := frequencyL1_le_twice_length m n
    linarith

/--
@isnad1 id=ne.1h2v.s5.3c04162659fa from=translated src=- shape=100f4671 vocab=7cd8bbc3
-/
theorem radialSymbol_ne_zero (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    radialSymbol m n ≠ 0 := by
  intro hz
  have h := radial_product_lower m n hmn
  norm_num [hz] at h

/--
@isnad1 id=ne.1h2v.s5.bf2b7917fdae from=translated src=- shape=100f4671 vocab=be8b4b1b
-/
theorem timeSymbol_ne_zero (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    timeSymbol m n ≠ 0 := by
  intro hz
  have h := time_product_lower m n hmn
  norm_num [hz] at h

/-- The radial inverse Fourier multiplier grows at most linearly in frequency.
@isnad1 id=le.1h2v.s6.d91808dcf9ca from=translated src=- shape=349d35a0 vocab=7dfb2aa3
-/
theorem radial_reciprocal_bound (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    |1 / radialSymbol m n| ≤ 6 * (1 + frequencyLength m n) := by
  rw [abs_div, abs_one]
  apply (div_le_iff₀ (abs_pos.mpr (radialSymbol_ne_zero m n hmn))).mpr
  have hb : |radialConjugate m n| ≤ 6 * (1 + frequencyLength m n) := by
    have := radialConjugate_upper m n
    have := frequencyL1_le_twice_length m n
    linarith
  calc
    1 ≤ |radialSymbol m n| * |radialConjugate m n| := radial_product_lower m n hmn
    _ ≤ |radialSymbol m n| * (6 * (1 + frequencyLength m n)) :=
      mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = _ := by ring

/-- The temporal inverse Fourier multiplier grows at most linearly in frequency.
@isnad1 id=le.1h2v.s6.67c53e1f126b from=translated src=- shape=349d35a0 vocab=6bc52e42
-/
theorem time_reciprocal_bound (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    |1 / timeSymbol m n| ≤ 6 * (1 + frequencyLength m n) := by
  rw [abs_div, abs_one]
  apply (div_le_iff₀ (abs_pos.mpr (timeSymbol_ne_zero m n hmn))).mpr
  have hb : |timeConjugate m n| ≤ 6 * (1 + frequencyLength m n) := by
    have := timeConjugate_upper m n
    have := frequencyL1_le_twice_length m n
    linarith
  calc
    1 ≤ |timeSymbol m n| * |timeConjugate m n| := time_product_lower m n hmn
    _ ≤ |timeSymbol m n| * (6 * (1 + frequencyLength m n)) :=
      mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = _ := by ring

/-- Repeated radial inversion has the corresponding finite polynomial loss.
@isnad1 id=le.1h3v.s6.77e4f6899868 from=translated src=- shape=62518f23 vocab=7897d58d
-/
theorem radial_inverse_power_bound (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) (p : ℕ) :
    |1 / radialSymbol m n| ^ p ≤ (6 * (1 + frequencyLength m n)) ^ p := by
  exact pow_le_pow_left₀ (abs_nonneg _) (radial_reciprocal_bound m n hmn) p

/-- Repeated temporal inversion has the corresponding finite polynomial loss.
@isnad1 id=le.1h3v.s6.d88bfdf5872e from=translated src=- shape=62518f23 vocab=84774ced
-/
theorem time_inverse_power_bound (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) (p : ℕ) :
    |1 / timeSymbol m n| ^ p ≤ (6 * (1 + frequencyLength m n)) ^ p := by
  exact pow_le_pow_left₀ (abs_nonneg _) (time_reciprocal_bound m n hmn) p

/-- Both estimates packaged for a nonzero integer vector.
@isnad1 id=and.1h1v.s7.101d7e7fea33 from=translated src=- shape=0946d57b vocab=42a677f2
-/
theorem graph_directions_diophantine (k : ℤ × ℤ) (hk : k ≠ 0) :
    (1 / 6 : ℝ) / (1 + frequencyLength k.1 k.2) ≤
        |(k.1 : ℝ) + (1 - Real.sqrt 2) * (k.2 : ℝ)| ∧
      (1 / 6 : ℝ) / (1 + frequencyLength k.1 k.2) ≤
        |(Real.sqrt 2 - 1) * (k.1 : ℝ) + (k.2 : ℝ)| := by
  have hmn : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
    by_cases hm : k.1 = 0
    · right
      intro hn
      exact hk (Prod.ext hm hn)
    · exact Or.inl hm
  constructor
  · simpa only [radialSymbol_formula] using radial_diophantine k.1 k.2 hmn
  · simpa only [timeSymbol_formula] using time_diophantine k.1 k.2 hmn

/-- The integer matrix `[[3,1],[1,5]]` acting on a frequency.-/
def coveringFrequency (k : ℤ × ℤ) : ℤ × ℤ :=
  (3 * k.1 + k.2, k.1 + 5 * k.2)

/--
@isnad1 id=injectiv.0h0v.s3.53733ae4bdbd from=translated src=- shape=31244855 vocab=fbf3abb7
-/
theorem coveringFrequency_injective : Function.Injective coveringFrequency := by
  intro k l hkl
  have h₁ := congrArg Prod.fst hkl
  have h₂ := congrArg Prod.snd hkl
  simp only [coveringFrequency] at h₁ h₂
  apply Prod.ext <;> linarith

/--
@isnad1 id=ne.1h1v.s5.1964d16aa26e from=translated src=- shape=429dfbad vocab=7901d84f
-/
theorem coveringFrequency_ne_zero (k : ℤ × ℤ) (hk : k ≠ 0) :
    coveringFrequency k ≠ 0 := by
  intro hz
  apply hk
  apply coveringFrequency_injective
  simpa [coveringFrequency] using hz

/-- The radial symbol scales by the smaller eigenvalue of the covering matrix.
@isnad1 id=eq.0h1v.s5.df0c204348f7 from=translated src=- shape=b776de6e vocab=bed9934b
-/
theorem radial_symbol_covering (k : ℤ × ℤ) :
    radialSymbol (coveringFrequency k).1 (coveringFrequency k).2 =
      (4 - Real.sqrt 2) * radialSymbol k.1 k.2 := by
  simp only [coveringFrequency, radialSymbol_formula, Int.cast_add,
    Int.cast_mul, Int.cast_ofNat]
  nlinarith [congrArg (fun x : ℝ => x * (k.2 : ℝ)) sqrt_two_square]

/-- The temporal symbol scales by the larger eigenvalue of the covering matrix.
@isnad1 id=eq.0h1v.s5.548f49035959 from=translated src=- shape=b776de6e vocab=d4b84fdf
-/
theorem time_symbol_covering (k : ℤ × ℤ) :
    timeSymbol (coveringFrequency k).1 (coveringFrequency k).2 =
      (4 + Real.sqrt 2) * timeSymbol k.1 k.2 := by
  simp only [coveringFrequency, timeSymbol_formula, Int.cast_add,
    Int.cast_mul, Int.cast_ofNat]
  nlinarith [congrArg (fun x : ℝ => x * (k.1 : ℝ)) sqrt_two_square]

/--
@isnad1 id=and.0h0v.s6.37bee058a2b0 from=translated src=- shape=3a02ad2e vocab=bc491239
-/
theorem covering_eigenvalues_gt_one :
    1 < 4 - Real.sqrt 2 ∧ 1 < 4 + Real.sqrt 2 := by
  constructor <;> nlinarith [sqrt_two_le_two, Real.sqrt_nonneg (2 : ℝ)]

end NavierStokes.DiophantineGraph
