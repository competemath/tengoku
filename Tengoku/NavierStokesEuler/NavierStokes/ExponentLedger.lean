import Tengoku.Seed.Data.Real.Basic
import Tengoku.Seed.Tactic.Linarith
import Tengoku.Seed.Tactic.NormNum
import Tengoku.Seed.Tactic.Ring

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Arithmetic of the residual-order ledger

The candidate manuscript, Proposition 10.3, assigns real
exponents to analytic estimates. This file checks the arithmetic of those
assignments, conditional on the estimates being valid. It does not define the
analytic classes, construct a correction, or prove an estimate for a PDE.

The manuscript fixes `κ = 10⁻⁵` in §8.1 and again in §10.2. The results below
hold uniformly for `0 ≤ κ ≤ 10⁻⁵` and `σ ≥ 1/5`. Fractions are exact rationals
in the real numbers; no floating-point calculation is used.
-/

namespace NavierStokes.ExponentLedger

noncomputable section

/-- The good-wave residual exponent `B = 1/2 + σ`.-/
def waveExponent (σ : ℝ) : ℝ := 1 / 2 + σ

/-- The mean and defect target exponent `C = 1 + σ`.-/
def meanExponent (σ : ℝ) : ℝ := 1 + σ

/-- The intermediate exponent `H₁ = C - 2κ`.-/
def meanUpdateExponent (σ κ : ℝ) : ℝ := meanExponent σ - 2 * κ

/-- Minimum of the four listed gains for the particular wave correction.-/
def particularGain (σ κ : ℝ) : ℝ :=
  min (min (min (1 / 2 - 3 * κ) (1 / 2 - κ))
    (waveExponent σ - κ)) (2 / 5)

/-- Minimum of the four listed gains for the signed wave correction.-/
def signedGain (σ κ : ℝ) : ℝ :=
  min (min (min (1 / 2 - 4 * κ) (2 / 5 - κ))
    (1 / 2 - 2 * κ)) (waveExponent σ - 3 * κ)

/-- The five distinct gains listed for the signed bar residual, after divergence.
The subtracted bump repeats the fourth bound and so contributes no new minimum.-/
def signedBarGain (σ κ : ℝ) : ℝ :=
  min (min (min (min (9 / 50 - 2 * κ) (1 / 2 - 3 * κ))
    (σ - 3 * κ)) (1 - κ)) (1 - 2 * κ)

/--
@isnad1 id=eq.0h1v.s5.d4b0c37abdfe from=translated src=- shape=ba4b0806 vocab=34503231
-/
theorem mean_eq_wave_add_half (σ : ℝ) :
    meanExponent σ = waveExponent σ + 1 / 2 := by
  unfold meanExponent waveExponent
  ring

/--
@isnad1 id=le.1h1v.s5.41c6c5eb8a5b from=translated src=- shape=c36eb009 vocab=6abe7193
-/
theorem wave_at_least_seven_tenths {σ : ℝ} (hσ : 1 / 5 ≤ σ) :
    7 / 10 ≤ waveExponent σ := by
  unfold waveExponent
  linarith

/--
@isnad1 id=le.1h1v.s5.bfe134f60ed4 from=translated src=- shape=c36eb009 vocab=f17927e4
-/
theorem mean_at_least_six_fifths {σ : ℝ} (hσ : 1 / 5 ≤ σ) :
    6 / 5 ≤ meanExponent σ := by
  unfold meanExponent
  linarith

/--
@isnad1 id=eq.0h1v.s6.3c7bfe52ad2f from=translated src=- shape=d52ffde4 vocab=3e0ceb28
-/
theorem wave_increment (σ : ℝ) :
    waveExponent (σ + 1 / 10) = waveExponent σ + 1 / 10 := by
  unfold waveExponent
  ring

/--
@isnad1 id=eq.0h1v.s6.d81c0638cb83 from=translated src=- shape=d52ffde4 vocab=1b9bd1b4
-/
theorem mean_increment (σ : ℝ) :
    meanExponent (σ + 1 / 10) = meanExponent σ + 1 / 10 := by
  unfold meanExponent
  ring

/--
@isnad1 id=le.1h1v.s6.4a846ce53e04 from=translated src=- shape=616954bc vocab=6a508dd0
-/
theorem parameter_lower_bound_preserved {σ : ℝ} (hσ : 1 / 5 ≤ σ) :
    1 / 5 ≤ σ + 1 / 10 := by
  linarith

/-! ## Step 1: particular correction -/

/-- The displayed lower bound is in fact equality for the stated parameter range.
@isnad1 id=eq.2h2v.s6.4cb1b70df1c9 from=translated src=- shape=fe798acf vocab=780e8f20
-/
theorem particular_gain_eq {σ κ : ℝ} (hσ : 1 / 5 ≤ σ)
    (hκ : κ ≤ 1 / 100000) :
    particularGain σ κ = 2 / 5 := by
  unfold particularGain waveExponent
  apply le_antisymm (min_le_right _ _)
  simp only [le_min_iff]
  exact ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, le_refl _⟩

/--
@isnad1 id=le.1h2v.s6.dac5eda4262f from=translated src=- shape=a04e487c vocab=20d36c13
-/
theorem particular_linear_margin {σ κ : ℝ} (hκ : κ ≤ 1 / 100000) :
    waveExponent σ + 2 / 5 ≤ waveExponent σ + 1 / 2 - 3 * κ := by
  linarith

/--
@isnad1 id=le.1h2v.s6.07d1ce5813bb from=translated src=- shape=793119f5 vocab=70b785f4
-/
theorem particular_old_wave_margin {σ κ : ℝ} (hκ : κ ≤ 1 / 100000) :
    waveExponent σ + 2 / 5 ≤ waveExponent σ + 1 / 2 - κ := by
  linarith

/--
@isnad1 id=le.2h2v.s6.9c7182e68940 from=translated src=- shape=5eea7589 vocab=20d36c13
-/
theorem particular_square_margin {σ κ : ℝ} (hσ : 1 / 5 ≤ σ)
    (hκ : κ ≤ 1 / 100000) :
    waveExponent σ + 2 / 5 ≤ 2 * waveExponent σ - κ := by
  unfold waveExponent
  linarith

/--
@isnad1 id=lt.2h2v.s6.0c39a6ca329e from=translated src=- shape=2977976f vocab=5b92bfd7
-/
theorem particular_gain_exceeds_tenth {σ κ : ℝ} (hσ : 1 / 5 ≤ σ)
    (hκ : κ ≤ 1 / 100000) :
    waveExponent (σ + 1 / 10) < waveExponent σ + particularGain σ κ := by
  rw [particular_gain_eq hσ hκ, wave_increment]
  linarith

/--
@isnad1 id=eq.0h1v.s5.3ede95b5c248 from=translated src=- shape=27424d54 vocab=34503231
-/
theorem particular_tensor_exponent (σ : ℝ) :
    waveExponent σ + 1 / 2 = meanExponent σ := by
  exact (mean_eq_wave_add_half σ).symm

/-! ## Step 2: signed correction -/

/--
@isnad1 id=eq.2h2v.s6.ef64b420d5cd from=translated src=- shape=0afd9b5d vocab=815c500b
-/
theorem signed_gain_eq {σ κ : ℝ} (hσ : 1 / 5 ≤ σ)
    (hκ : κ ≤ 1 / 100000) :
    signedGain σ κ = 2 / 5 - κ := by
  unfold signedGain waveExponent
  apply le_antisymm
  · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  · simp only [le_min_iff]
    exact ⟨⟨⟨by linarith, le_refl _⟩, by linarith⟩, by linarith⟩

/--
@isnad1 id=lt.2h2v.s6.efea30b578a2 from=translated src=- shape=2977976f vocab=255fb0a1
-/
theorem signed_gain_exceeds_tenth {σ κ : ℝ} (hσ : 1 / 5 ≤ σ)
    (hκ : κ ≤ 1 / 100000) :
    waveExponent (σ + 1 / 10) < waveExponent σ + signedGain σ κ := by
  rw [signed_gain_eq hσ hκ, wave_increment]
  linarith

/--
@isnad1 id=eq.0h2v.s6.4908e71c039d from=translated src=- shape=c0535dcc vocab=6c5ba57c
-/
theorem signed_old_difference_identity (σ κ : ℝ) :
    waveExponent σ + 17 / 25 - κ = meanExponent σ + 9 / 50 - κ := by
  unfold waveExponent meanExponent
  ring

/--
@isnad1 id=eq.0h2v.s6.a190d3902e08 from=translated src=- shape=80e3a611 vocab=cc05ec36
-/
theorem signed_square_identity (σ κ : ℝ) :
    2 * waveExponent σ - 2 * κ = meanExponent σ + σ - 2 * κ := by
  unfold waveExponent meanExponent
  ring

/--
@isnad1 id=eq.0h2v.s6.c861a6214b76 from=translated src=- shape=9fad21bc vocab=60419309
-/
theorem signed_old_difference_after_divergence (σ κ : ℝ) :
    (waveExponent σ + 17 / 25 - κ) - κ =
      meanExponent σ + (9 / 50 - 2 * κ) := by
  unfold waveExponent meanExponent
  ring

/--
@isnad1 id=eq.0h2v.s6.92a1ef5590b2 from=translated src=- shape=a47fefd9 vocab=352ab572
-/
theorem signed_curl_after_divergence (σ κ : ℝ) :
    (meanExponent σ + 1 / 2 - 2 * κ) - κ =
      meanExponent σ + (1 / 2 - 3 * κ) := by
  ring

/--
@isnad1 id=eq.0h2v.s6.0283a45ac86f from=translated src=- shape=74b6827d vocab=cc05ec36
-/
theorem signed_square_after_divergence (σ κ : ℝ) :
    (2 * waveExponent σ - 2 * κ) - κ =
      meanExponent σ + (σ - 3 * κ) := by
  unfold waveExponent meanExponent
  ring

/--
@isnad1 id=lt.1h1v.s6.28c297a70a57 from=translated src=- shape=36d9750a vocab=103e99f5
-/
theorem old_difference_bar_margin {κ : ℝ} (hκ : κ ≤ 1 / 100000) :
    17 / 100 < 9 / 50 - 2 * κ := by
  linarith

/--
@isnad1 id=lt.1h1v.s6.1f0257d0bd97 from=translated src=- shape=36d9750a vocab=103e99f5
-/
theorem curl_bar_margin {κ : ℝ} (hκ : κ ≤ 1 / 100000) :
    17 / 100 < 1 / 2 - 3 * κ := by
  linarith

/--
@isnad1 id=lt.2h2v.s6.0ea2b09903fb from=translated src=- shape=6f33d517 vocab=103e99f5
-/
theorem square_bar_margin {σ κ : ℝ} (hσ : 1 / 5 ≤ σ)
    (hκ : κ ≤ 1 / 100000) :
    17 / 100 < σ - 3 * κ := by
  linarith

/--
@isnad1 id=lt.1h1v.s6.19b11ae16809 from=translated src=- shape=a66eb7d9 vocab=dea537f2
-/
theorem axial_bar_margin {κ : ℝ} (hκ : κ ≤ 1 / 100000) :
    17 / 100 < 1 - κ := by
  linarith

/--
@isnad1 id=lt.1h1v.s6.3c2f4a5c873c from=translated src=- shape=96732bfe vocab=103e99f5
-/
theorem pressure_bar_margin {κ : ℝ} (hκ : κ ≤ 1 / 100000) :
    17 / 100 < 1 - 2 * κ := by
  linarith

/-- Every listed contribution exceeds the claimed `.17` bar-residual gain.
@isnad1 id=lt.2h2v.s6.95a13b83fc44 from=translated src=- shape=013a444b vocab=9268a48d
-/
theorem signed_bar_gain_exceeds_seventeen_hundredths {σ κ : ℝ}
    (hσ : 1 / 5 ≤ σ) (hκ : κ ≤ 1 / 100000) :
    17 / 100 < signedBarGain σ κ := by
  unfold signedBarGain
  simp only [lt_min_iff]
  exact ⟨⟨⟨⟨old_difference_bar_margin hκ, curl_bar_margin hκ⟩,
    square_bar_margin hσ hκ⟩, axial_bar_margin hκ⟩, pressure_bar_margin hκ⟩

/-! ## Steps 3 and 4: mean and defect updates -/

/--
@isnad1 id=eq.0h2v.s6.e38332c0270f from=translated src=- shape=699ef751 vocab=7a6bf1c6
-/
theorem mean_update_wave_identity (σ κ : ℝ) :
    meanUpdateExponent σ κ = waveExponent σ + 1 / 2 - 2 * κ := by
  unfold meanUpdateExponent
  rw [mean_eq_wave_add_half]

/--
@isnad1 id=lt.1h2v.s6.bac37161abb5 from=translated src=- shape=625589d1 vocab=f8e79f2a
-/
theorem mean_update_wave_margin {σ κ : ℝ} (hκ : κ ≤ 1 / 100000) :
    waveExponent (σ + 1 / 10) < meanUpdateExponent σ κ := by
  rw [mean_update_wave_identity, wave_increment]
  linarith

/--
@isnad1 id=eq.0h2v.s6.5bcee4f1c376 from=translated src=- shape=e0c6514c vocab=cf3fdbba
-/
theorem temporal_mean_gain_identity (σ κ : ℝ) :
    meanUpdateExponent σ κ + 1 - 2 * κ = meanExponent σ + (1 - 4 * κ) := by
  unfold meanUpdateExponent
  ring

/--
@isnad1 id=eq.1h1v.s6.812acf541e39 from=translated src=- shape=a0bd1195 vocab=cceb0465
-/
theorem completed_mean_gain_eq {κ : ℝ} (hκ : κ ≤ 1 / 100000) :
    min (17 / 100) (1 - 4 * κ) = 17 / 100 := by
  apply min_eq_left
  linarith

/--
@isnad1 id=lt.1h2v.s7.805a49b2c961 from=translated src=- shape=d2c13c47 vocab=37d6bce4
-/
theorem completed_mean_margin {σ κ : ℝ} (hκ : κ ≤ 1 / 100000) :
    meanExponent (σ + 1 / 10) <
      meanExponent σ + min (17 / 100) (1 - 4 * κ) := by
  rw [completed_mean_gain_eq hκ, mean_increment]
  linarith

/--
@isnad1 id=eq.0h2v.s6.ba02fcb8d9c1 from=translated src=- shape=42a6fdde vocab=6e3af196
-/
theorem rank_defect_gain_identity (σ κ : ℝ) :
    meanUpdateExponent σ κ + 9 / 10 - 2 * κ =
      meanExponent σ + 9 / 10 - 4 * κ := by
  unfold meanUpdateExponent
  ring

/--
@isnad1 id=lt.1h2v.s6.2da53322142c from=translated src=- shape=900c9589 vocab=229b0782
-/
theorem completed_defect_margin {σ κ : ℝ} (hκ : κ ≤ 1 / 100000) :
    meanExponent (σ + 1 / 10) < meanExponent σ + 9 / 10 - 4 * κ := by
  rw [mean_increment]
  linarith

/-! ## Cumulative exponent bounds -/

/--
@isnad1 id=le.2h2v.s6.416a0afdad17 from=translated src=- shape=1ebea0a4 vocab=caf8520e
-/
theorem signed_increment_lower_bound {σ κ : ℝ} (hσ : 1 / 5 ≤ σ)
    (hκ : κ ≤ 1 / 100000) :
    69999 / 100000 ≤ waveExponent σ - κ := by
  unfold waveExponent
  linarith

/--
@isnad1 id=lt.2h2v.s6.699bfcd46df2 from=translated src=- shape=a540d864 vocab=315960aa
-/
theorem signed_increment_above_cumulative_difference {σ κ : ℝ}
    (hσ : 1 / 5 ≤ σ) (hκ : κ ≤ 1 / 100000) :
    17 / 25 < waveExponent σ - κ := by
  have h := signed_increment_lower_bound hσ hκ
  linarith

/--
@isnad1 id=lt.1h1v.s5.07d8165be90c from=translated src=- shape=06463825 vocab=df20e384
-/
theorem particular_increment_above_cumulative_difference {σ : ℝ}
    (hσ : 1 / 5 ≤ σ) :
    17 / 25 < waveExponent σ := by
  have h := wave_at_least_seven_tenths hσ
  linarith

/--
@isnad1 id=lt.2h2v.s6.8bdb9c117f49 from=translated src=- shape=013a444b vocab=e9845b00
-/
theorem mean_increment_above_cumulative_mean {σ κ : ℝ}
    (hσ : 1 / 5 ≤ σ) (hκ : κ ≤ 1 / 100000) :
    9 / 10 < meanUpdateExponent σ κ := by
  unfold meanUpdateExponent meanExponent
  linarith

/--
@isnad1 id=lt.2h2v.s6.7f469b7ef1ed from=translated src=- shape=d6350fde vocab=b86be79f
-/
theorem radial_increment_above_cumulative_radial {σ κ : ℝ}
    (hσ : 1 / 5 ≤ σ) (hκ : κ ≤ 1 / 100000) :
    19 / 10 < meanUpdateExponent σ κ + 1 := by
  have h := mean_increment_above_cumulative_mean hσ hκ
  linarith

/--
@isnad1 id=lt.1h1v.s6.3cfdaf7098f6 from=translated src=- shape=8a766b20 vocab=7b910a81
-/
theorem particular_pressure_above_cumulative_mean {σ : ℝ}
    (hσ : 1 / 5 ≤ σ) :
    9 / 10 < waveExponent σ + 1 / 2 := by
  have h := wave_at_least_seven_tenths hσ
  linarith

/--
@isnad1 id=lt.2h2v.s7.360ec714c377 from=translated src=- shape=de540d16 vocab=b77a336f
-/
theorem signed_pressure_above_cumulative_mean {σ κ : ℝ}
    (hσ : 1 / 5 ≤ σ) (hκ : κ ≤ 1 / 100000) :
    9 / 10 < waveExponent σ - κ + 1 / 2 := by
  have h := signed_increment_lower_bound hσ hκ
  linarith

/-! ## Exact fixed choice and quantifier bookkeeping -/

/--
@isnad1 id=and.0h0v.s6.3f29ec8f8181 from=translated src=- shape=067ff158 vocab=951fdf53
-/
theorem manuscript_kappa_admissible :
    (0 : ℝ) ≤ 1 / 100000 ∧ (1 / 100000 : ℝ) ≤ 1 / 100000 := by
  norm_num

/-- A stricter `κ < 10⁻⁶` also suffices, but is not the manuscript's choice.
@isnad1 id=le.1h1v.s5.a1aef4d21c7d from=translated src=- shape=0100244f vocab=19b173a5
-/
theorem smaller_kappa_admissible {κ : ℝ} (hκ : κ < 1 / 1000000) :
    κ ≤ 1 / 100000 := by
  linarith

/-- The most restrictive `.17` bar margin has this exact threshold.
@isnad1 id=iff.0h1v.s6.eb71a24b8543 from=translated src=- shape=29c126ad vocab=03c2a7d7
-/
theorem old_difference_bar_margin_iff (κ : ℝ) :
    17 / 100 < 9 / 50 - 2 * κ ↔ κ < 1 / 200 := by
  constructor <;> intro h <;> linarith

/-- Iterated accuracy parameters; this does not assert existence of the iterates.-/
def stageParameter (n : ℕ) : ℝ := 1 / 5 + (n : ℝ) / 10

/--
@isnad1 id=eq.0h0v.s4.f15be9c9e1e6 from=translated src=- shape=4683683d vocab=a2320180
-/
theorem stage_parameter_zero : stageParameter 0 = 1 / 5 := by
  norm_num [stageParameter]

/--
@isnad1 id=eq.0h1v.s5.8bc2402a6e9b from=translated src=- shape=de47fe30 vocab=ce7960ae
-/
theorem stage_parameter_succ (n : ℕ) :
    stageParameter (n + 1) = stageParameter n + 1 / 10 := by
  unfold stageParameter
  push_cast
  ring

/--
@isnad1 id=le.0h1v.s4.57bdcb372549 from=translated src=- shape=35953d7b vocab=8d9da102
-/
theorem stage_parameter_admissible (n : ℕ) :
    1 / 5 ≤ stageParameter n := by
  unfold stageParameter
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- The same fixed κ works for the numerical comparisons at every finite stage.
@isnad1 id=and.1h2v.s8.a46e18d0cfc7 from=translated src=- shape=c022f542 vocab=07b7459e
-/
theorem all_stage_arithmetic (n : ℕ) {κ : ℝ} (hκ : κ ≤ 1 / 100000) :
    waveExponent (stageParameter (n + 1)) <
        waveExponent (stageParameter n) + particularGain (stageParameter n) κ ∧
    waveExponent (stageParameter (n + 1)) <
        waveExponent (stageParameter n) + signedGain (stageParameter n) κ ∧
    waveExponent (stageParameter (n + 1)) < meanUpdateExponent (stageParameter n) κ ∧
    meanExponent (stageParameter (n + 1)) <
        meanExponent (stageParameter n) + min (17 / 100) (1 - 4 * κ) ∧
    meanExponent (stageParameter (n + 1)) <
        meanExponent (stageParameter n) + 9 / 10 - 4 * κ := by
  rw [stage_parameter_succ]
  exact ⟨particular_gain_exceeds_tenth (stage_parameter_admissible n) hκ,
    signed_gain_exceeds_tenth (stage_parameter_admissible n) hκ,
    mean_update_wave_margin hκ, completed_mean_margin hκ, completed_defect_margin hκ⟩

end

end NavierStokes.ExponentLedger
