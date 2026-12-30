import Tengoku.Seed.Probability.ProbabilityMassFunction.Integrals

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Finite probability laws for sampling with replacement

A nonnegative finite probability vector defines a probability measure,
whose expectations are weighted finite sums. Product laws give independent draws.
Source: Drineas–Kannan–Mahoney 2006, *SIAM J. Comput.* 36 (sampling-based matrix multiplication).
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Tengoku.Nlalib.NLAlib

/-- Normalize real finite weights to nonnegative masses. The definition is total;
its probability-vector theorem assumes nonnegative weights with positive total mass.-/
def normalizedSamplingProbabilities {ι : Type*} [Fintype ι] (u : ι → ℝ) : ι → ℝ≥0 :=
  fun i => Real.toNNReal (u i / ∑ j, u j)

/-- Nonnegative finite weights with positive total mass normalize to a probability
vector. Zero weights remain zero, so empty supports are never assigned a false law.
@isnad1 id=eq.2h2v.s6.3ab76e285554 from=translated src=- shape=16b96a90 vocab=99cc175b
-/
theorem sum_normalizedSamplingProbabilities {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (ht : 0 < ∑ i, u i) :
    ∑ i, normalizedSamplingProbabilities u i = 1 := by
  apply NNReal.coe_injective
  simp only [NNReal.coe_sum, NNReal.coe_one, normalizedSamplingProbabilities]
  simp_rw [Real.coe_toNNReal _ (div_nonneg (hu _) ht.le)]
  rw [← Finset.sum_div, div_self ht.ne']

/-- Each normalized finite mass is the original weight divided by total weight,
on the intended nonnegative, positive-mass domain.
@isnad1 id=eq.2h3v.s6.15b6e12f16d3 from=translated src=- shape=ae2af572 vocab=045ff0df
-/
theorem coe_normalizedSamplingProbabilities {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (ht : 0 < ∑ i, u i) (i : ι) :
    (normalizedSamplingProbabilities u i : ℝ) = u i / ∑ j, u j :=
  Real.coe_toNNReal _ (div_nonneg (hu i) ht.le)

/-- The occurrence count of an index in a finite sample list.-/
def sampleCount {ι : Type*} [DecidableEq ι] {s : ℕ} (ω : Fin s → ι) (i : ι) : ℕ :=
  (Finset.univ.filter (fun j => ω j = i)).card

/-- Summing over a sample list agrees with grouping its entries by occurrence count.
This is the deterministic realization bridge between list and count-vector algorithms.
@isnad1 id=eq.0h5v.s6.4b75f7960837 from=translated src=- shape=1daa9708 vocab=b11833d4
-/
theorem sum_sampleCount_nsmul {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] {s : ℕ} (ω : Fin s → ι) (f : ι → M) :
    (∑ i, sampleCount ω i • f i) = ∑ j, f (ω j) := by
  simpa only [sampleCount, Finset.sum_const] using
    Finset.sum_fiberwise' (Finset.univ : Finset (Fin s)) ω f

/-- The number of distinct sampled indices never exceeds the number of draws.
@isnad1 id=le.0h3v.s6.fbf763b4ae9e from=translated src=- shape=f32334e7 vocab=d67e15b1
-/
theorem card_sampleCount_support_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} (ω : Fin s → ι) :
    (Finset.univ.filter (fun i => sampleCount ω i ≠ 0)).card ≤ s := by
  have he : Finset.univ.filter (fun i => sampleCount ω i ≠ 0) = Finset.univ.image ω := by
    ext i
    simp [sampleCount]
  rw [he]
  exact Finset.card_image_le.trans (by simp)

/-- The probability mass function specified by a finite nonnegative vector
summing to one. Source: Drineas–Kannan–Mahoney 2006, §4.-/
def finiteSamplingPMF {ι : Type*} [Fintype ι] (p : ι → ℝ≥0) (hp : ∑ i, p i = 1) : PMF ι :=
  PMF.ofFintype (fun i => (p i : ℝ≥0∞)) (by exact_mod_cast hp)

/-- The discrete probability measure with masses `p i`.
Source: Drineas–Kannan–Mahoney 2006, §4.-/
def finiteSamplingLaw {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (p : ι → ℝ≥0) (hp : ∑ i, p i = 1) : Measure ι :=
  (finiteSamplingPMF p hp).toMeasure

/-- A finite sampling law is a probability measure. Source: the PMF construction;
supports `leverage-sampling-ose` and `amm-sampling`.
@isnad1 id=isprobab.1h2v.s5.3053210ed07a from=translated src=- shape=90ff82e4 vocab=62f96083
-/
instance finiteSamplingLaw_isProbabilityMeasure {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] (p : ι → ℝ≥0) (hp : ∑ i, p i = 1) :
    IsProbabilityMeasure (finiteSamplingLaw p hp) := by
  unfold finiteSamplingLaw
  infer_instance

/-- Sampling expectations are the weighted finite sum, with zero masses
contributing zero. Source: Drineas–Kannan–Mahoney 2006, §4.
@isnad1 id=eq.1h4v.s7.af9de992b259 from=translated src=- shape=0fa47025 vocab=aab1fd86
-/
theorem integral_finiteSamplingLaw {ι E : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : ι → ℝ≥0) (hp : ∑ i, p i = 1) (f : ι → E) :
    ∫ i, f i ∂finiteSamplingLaw p hp = ∑ i, (p i : ℝ) • f i := by
  rw [finiteSamplingLaw, PMF.integral_eq_sum]
  simp [finiteSamplingPMF]

/-- The mass of a sampled index is precisely its specified probability.
Source: Drineas–Kannan–Mahoney 2006, §4.
@isnad1 id=eq.1h3v.s6.a3efd4a48cc2 from=translated src=- shape=391ef31d vocab=3cbed2ca
-/
theorem finiteSamplingLaw_singleton {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (p : ι → ℝ≥0) (hp : ∑ i, p i = 1) (i : ι) :
    finiteSamplingLaw p hp {i} = p i := by
  rw [finiteSamplingLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
  simp [finiteSamplingPMF]

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
