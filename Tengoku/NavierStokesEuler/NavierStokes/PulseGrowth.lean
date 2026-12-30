import Tengoku.Seed.Analysis.Real.Sqrt
import Tengoku.Seed.Tactic.FieldSimp
import Tengoku.Seed.Tactic.Linarith
import Tengoku.Seed.Tactic.Ring

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Reference pulse growth

This file verifies the scalar reference growth calculation in Lemma 8.5 and
Proposition A.4 of the supplied manuscript. The denominator `(1 + u^2)^(3/2)`
is written as `(1 + u^2) * sqrt (1 + u^2)` to avoid fractional-power notation.
These results do not assert bounds on the actual variable-coefficient ODE or
on its parameter derivatives.
-/

namespace NavierStokes.PulseGrowth

/-- Scalar growth of the positive reference mode after the chosen viscous damping.-/
noncomputable def netGrowth (lam u s : ℝ) : ℝ :=
  lam / Real.sqrt (1 + s ^ 2) -
    lam * (1 + s ^ 2) / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))

/--
@isnad1 id=lt.0h1v.s5.17bc9c77b017 from=translated src=- shape=b7e566ab vocab=65df512c
-/
theorem one_add_sq_pos (s : ℝ) : 0 < 1 + s ^ 2 := by
  positivity

/--
@isnad1 id=lt.0h1v.s5.2b99a925531c from=translated src=- shape=2f69cd06 vocab=08bd26e6
-/
theorem radius_pos (s : ℝ) : 0 < Real.sqrt (1 + s ^ 2) :=
  Real.sqrt_pos.2 (one_add_sq_pos s)

/--
@isnad1 id=lt.0h1v.s6.cfdd5a26c600 from=translated src=- shape=c2a5a46a vocab=3451a401
-/
theorem dampingDenominator_pos (u : ℝ) :
    0 < (1 + u ^ 2) * Real.sqrt (1 + u ^ 2) :=
  mul_pos (one_add_sq_pos u) (radius_pos u)

/-- The three-halves denominator is the cube of the positive square root.
@isnad1 id=eq.0h1v.s6.863decea0863 from=translated src=- shape=67f20136 vocab=0c7948ee
-/
theorem dampingDenominator_eq_radius_cube (u : ℝ) :
    (1 + u ^ 2) * Real.sqrt (1 + u ^ 2) = (Real.sqrt (1 + u ^ 2)) ^ 3 := by
  calc
    (1 + u ^ 2) * Real.sqrt (1 + u ^ 2) =
        (Real.sqrt (1 + u ^ 2)) ^ 2 * Real.sqrt (1 + u ^ 2) := by
          rw [Real.sq_sqrt (le_of_lt (one_add_sq_pos u))]
    _ = (Real.sqrt (1 + u ^ 2)) ^ 3 := by ring

/-- Squaring the proposed positive eigenvalue gives the reference discriminant.
@isnad1 id=eq.0h2v.s6.f94efbd58dc1 from=translated src=- shape=2ab225f5 vocab=dca88b51
-/
theorem reference_eigenvalue_square (lam s : ℝ) :
    (lam / Real.sqrt (1 + s ^ 2)) ^ 2 = lam ^ 2 / (1 + s ^ 2) := by
  rw [div_pow, Real.sq_sqrt (le_of_lt (one_add_sq_pos s))]

/-- Characteristic equation for the two off-diagonal reference coefficients.

Here `a = 2 F₀ Nθ` and `b = -(2 F₀ Nθ + |g₀|)` in the manuscript.
The hypothesis is the manuscript's definition of the squared reference rate;
its positivity from the geometric cone is not assumed to have been established.
@isnad1 id=eq.1h4v.s7.c47a988ab1c6 from=translated src=- shape=9ee7aa93 vocab=364e2648
-/
theorem reference_characteristic_equation {a b lam s : ℝ} (hdisc : lam ^ 2 = a * b) :
    (lam / Real.sqrt (1 + s ^ 2)) ^ 2 - (a / (1 + s ^ 2)) * b = 0 := by
  rw [reference_eigenvalue_square, hdisc]
  ring

/-- Reversing the sign of the slot parameter does not change the growth.
@isnad1 id=eq.0h3v.s4.ff41b3b36025 from=translated src=- shape=eaf4a99a vocab=a884eca4
-/
theorem netGrowth_even (lam u s : ℝ) :
    netGrowth lam u (-s) = netGrowth lam u s := by
  simp [netGrowth]

/-- The prescribed damping exactly cancels growth at the threshold.
@isnad1 id=eq.0h2v.s4.a4916e58f1ab from=translated src=- shape=c2a510d9 vocab=048319e9
-/
theorem netGrowth_at_threshold (lam u : ℝ) : netGrowth lam u u = 0 := by
  unfold netGrowth
  field_simp [ne_of_gt (one_add_sq_pos u), ne_of_gt (radius_pos u)]; ring

/-- Strict decrease in squared distance from zero, for a positive reference rate.
@isnad1 id=lt.2h4v.s6.e6eba852f237 from=translated src=- shape=c677a8fe vocab=eb989a14
-/
theorem netGrowth_strictAnti_sq {lam u s t : ℝ} (hlam : 0 < lam)
    (hst : s ^ 2 < t ^ 2) : netGrowth lam u t < netGrowth lam u s := by
  have hst' : 1 + s ^ 2 < 1 + t ^ 2 := by linarith
  have hr : Real.sqrt (1 + s ^ 2) < Real.sqrt (1 + t ^ 2) :=
    Real.sqrt_lt_sqrt (le_of_lt (one_add_sq_pos s)) hst'
  have hg : lam / Real.sqrt (1 + t ^ 2) < lam / Real.sqrt (1 + s ^ 2) := by
    apply (div_lt_div_iff₀ (radius_pos t) (radius_pos s)).2
    exact mul_lt_mul_of_pos_left hr hlam
  have hd : lam * (1 + s ^ 2) / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2)) <
      lam * (1 + t ^ 2) / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2)) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hst' hlam) (dampingDenominator_pos u)
  exact sub_lt_sub hg hd

/--
@isnad1 id=eq.1h4v.s5.8481590ba50a from=translated src=- shape=8361d77d vocab=a3596d1a
-/
theorem netGrowth_eq_of_sq_eq {lam u s t : ℝ} (hst : s ^ 2 = t ^ 2) :
    netGrowth lam u s = netGrowth lam u t := by
  simp only [netGrowth, hst]

/-- Growth is positive strictly inside either threshold.
@isnad1 id=lt.2h3v.s5.c569d5282e9d from=translated src=- shape=af8d68d9 vocab=13d0b7f3
-/
theorem netGrowth_pos_of_abs_lt {lam u s : ℝ} (hlam : 0 < lam)
    (hs : |s| < |u|) : 0 < netGrowth lam u s := by
  have h := netGrowth_strictAnti_sq (u := u) hlam (sq_lt_sq.2 hs)
  simpa only [netGrowth_at_threshold] using h

/-- Growth vanishes at both signed thresholds.
@isnad1 id=eq.1h3v.s4.1a548c5d7820 from=translated src=- shape=57738cb4 vocab=52628ca8
-/
theorem netGrowth_zero_of_abs_eq {lam u s : ℝ} (hs : |s| = |u|) :
    netGrowth lam u s = 0 := by
  have hsq : s ^ 2 = u ^ 2 := by
    calc
      s ^ 2 = |s| ^ 2 := (sq_abs s).symm
      _ = |u| ^ 2 := by rw [hs]
      _ = u ^ 2 := sq_abs u
  rw [netGrowth_eq_of_sq_eq hsq, netGrowth_at_threshold]

/-- Growth is negative outside either threshold.
@isnad1 id=lt.2h3v.s5.0141848fb517 from=translated src=- shape=3df95126 vocab=13d0b7f3
-/
theorem netGrowth_neg_of_abs_gt {lam u s : ℝ} (hlam : 0 < lam)
    (hs : |u| < |s|) : netGrowth lam u s < 0 := by
  have h := netGrowth_strictAnti_sq (u := u) hlam (sq_lt_sq.2 hs)
  simpa only [netGrowth_at_threshold] using h

/-- A complete positive/zero/negative classification for a positive reference rate.
@isnad1 id=and.1h3v.s6.5b49fbe806bc from=translated src=- shape=4f6f03cd vocab=13d0b7f3
-/
theorem netGrowth_sign {lam u s : ℝ} (hlam : 0 < lam) :
    (0 < netGrowth lam u s ↔ |s| < |u|) ∧
    (netGrowth lam u s = 0 ↔ |s| = |u|) ∧
    (netGrowth lam u s < 0 ↔ |u| < |s|) := by
  rcases lt_trichotomy |s| |u| with hs | hs | hs
  · have hg := netGrowth_pos_of_abs_lt (lam := lam) hlam hs
    constructor
    · exact ⟨fun _ => hs, fun _ => hg⟩
    constructor
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
  · have hg : netGrowth lam u s = 0 := netGrowth_zero_of_abs_eq hs
    constructor
    · constructor <;> intro h <;> linarith
    constructor
    · exact ⟨fun _ => hs, fun _ => hg⟩
    · constructor <;> intro h <;> linarith
  · have hg := netGrowth_neg_of_abs_gt (lam := lam) hlam hs
    constructor
    · constructor <;> intro h <;> linarith
    constructor
    · constructor <;> intro h <;> linarith
    · exact ⟨fun _ => hs, fun _ => hg⟩

/-- For positive magnitudes the reference growth is strictly decreasing.
@isnad1 id=strictan.1h2v.s5.f7dc0a758b00 from=translated src=- shape=d757789d vocab=b281fa33
-/
theorem netGrowth_strictAntiOn_nonneg {lam u : ℝ} (hlam : 0 < lam) :
    StrictAntiOn (netGrowth lam u) (Set.Ici 0) := by
  intro s hs t ht hst
  have hs0 : 0 ≤ s := hs
  have ht0 : 0 ≤ t := ht
  apply netGrowth_strictAnti_sq hlam
  apply sq_lt_sq.2
  simpa only [abs_of_nonneg hs0, abs_of_nonneg ht0] using hst

/-- Magnitude of either signed schedule, in the slot-time variable.-/
noncomputable def slotMagnitude (u ell v : ℝ) : ℝ := u / 2 + u * v / ell

/--
@isnad1 id=eq.1h2v.s5.dbf30860c483 from=translated src=- shape=c2569405 vocab=8c67d2ad
-/
theorem slotMagnitude_midpoint (u ell : ℝ) (hell : ell ≠ 0) :
    slotMagnitude u ell (ell / 2) = u := by
  unfold slotMagnitude
  field_simp; ring

/--
@isnad1 id=le.3h3v.s5.d768297aeae4 from=translated src=- shape=10bfa5ba vocab=0de72e3d
-/
theorem slotMagnitude_nonneg {u ell v : ℝ} (hu : 0 ≤ u) (hell : 0 < ell)
    (hv : 0 ≤ v) : 0 ≤ slotMagnitude u ell v := by
  unfold slotMagnitude
  positivity

/--
@isnad1 id=lt.3h3v.s5.7d0cfc64b129 from=translated src=- shape=739a9b58 vocab=08a18c57
-/
theorem slotMagnitude_lt_threshold {u ell v : ℝ} (hu : 0 < u) (hell : 0 < ell)
    (hv : v < ell / 2) : slotMagnitude u ell v < u := by
  have hdiv : u * v / ell < u / 2 := (div_lt_iff₀ hell).2 (by nlinarith)
  unfold slotMagnitude
  linarith

/--
@isnad1 id=lt.3h3v.s5.8d872d6db0c8 from=translated src=- shape=9919aff1 vocab=08a18c57
-/
theorem slotMagnitude_gt_threshold {u ell v : ℝ} (hu : 0 < u) (hell : 0 < ell)
    (hv : ell / 2 < v) : u < slotMagnitude u ell v := by
  have hdiv : u / 2 < u * v / ell := (lt_div_iff₀ hell).2 (by nlinarith)
  unfold slotMagnitude
  linarith

/-- Positive reference growth on the first half of a slot.
@isnad1 id=lt.5h4v.s6.eb041f83c609 from=translated src=- shape=d8d66584 vocab=34905e41
-/
theorem netGrowth_slot_positive {lam u ell v : ℝ} (hlam : 0 < lam) (hu : 0 < u)
    (hell : 0 < ell) (hv : 0 ≤ v) (hmid : v < ell / 2) :
    0 < netGrowth lam u (slotMagnitude u ell v) := by
  apply netGrowth_pos_of_abs_lt hlam
  rw [abs_of_nonneg (slotMagnitude_nonneg (le_of_lt hu) hell hv), abs_of_pos hu]
  exact slotMagnitude_lt_threshold hu hell hmid

/-- Zero reference growth at the slot midpoint.
@isnad1 id=eq.1h3v.s5.78abf311f547 from=translated src=- shape=e768512c vocab=38043461
-/
theorem netGrowth_slot_midpoint (lam u ell : ℝ) (hell : ell ≠ 0) :
    netGrowth lam u (slotMagnitude u ell (ell / 2)) = 0 := by
  rw [slotMagnitude_midpoint u ell hell, netGrowth_at_threshold]

/-- Negative reference growth on the second half of a slot (and beyond).
@isnad1 id=lt.4h4v.s6.a6a50a85f4b3 from=translated src=- shape=b9b62b40 vocab=e3046a18
-/
theorem netGrowth_slot_negative {lam u ell v : ℝ} (hlam : 0 < lam) (hu : 0 < u)
    (hell : 0 < ell) (hmid : ell / 2 < v) :
    netGrowth lam u (slotMagnitude u ell v) < 0 := by
  have hv : 0 ≤ v := by linarith
  apply netGrowth_neg_of_abs_gt hlam
  rw [abs_of_pos hu, abs_of_nonneg (slotMagnitude_nonneg (le_of_lt hu) hell hv)]
  exact slotMagnitude_gt_threshold hu hell hmid

end NavierStokes.PulseGrowth
