import Tengoku.NavierStokesEuler.NavierStokes.HeatProfileExtension

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-! Exact endpoint jets and quantitative small-argument estimates for the
gamma integral in `heat:exterior`. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NavierStokes.AppendixHeatResults

open RadialHeatProfile

/-- The rising factorial used in the manuscript.-/
def rising (b : ℝ) (n : ℕ) : ℝ := ∏ k ∈ Finset.range n, (b + k)

theorem rising_zero (b : ℝ) : rising b 0 = 1 := by simp [rising]

theorem rising_succ (b : ℝ) (n : ℕ) :
    rising b (n + 1) = rising b n * (b + n) := by
  simp [rising, Finset.prod_range_succ]

theorem rising_nonneg {b : ℝ} (hb : 0 ≤ b) (n : ℕ) : 0 ≤ rising b n := by
  apply Finset.prod_nonneg
  intro k _
  positivity

theorem rising_pos {b : ℝ} (hb : 0 < b) (n : ℕ) : 0 < rising b n := by
  apply Finset.prod_pos
  intro k _
  positivity

theorem rising_succ_left (b : ℝ) (n : ℕ) :
    rising b (n + 1) = b * rising (1 + b) n := by
  induction n with
  | zero => simp [rising_succ, rising_zero]
  | succ n ih =>
    rw [rising_succ b (n + 1), ih, rising_succ (1 + b) n]
    push_cast
    ring

theorem derivativeCoeff_eq_rising (h : ℝ) (n : ℕ) :
    derivativeCoeff (1 + h) n = (-1 : ℝ) ^ n * rising h n := by
  induction n with
  | zero => simp [derivativeCoeff, rising_zero]
  | succ n ih => rw [derivativeCoeff, ih, rising_succ, pow_succ]; ring

theorem gamma_add_nat {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Real.Gamma (a + n) = Real.Gamma a * rising a n := by
  induction n with
  | zero => simp [rising_zero]
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
      Real.Gamma_add_one (by positivity : a + (n : ℝ) ≠ 0), ih, rising_succ]
    ring

end NavierStokes.AppendixHeatResults
