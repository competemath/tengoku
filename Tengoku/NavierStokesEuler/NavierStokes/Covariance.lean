import Tengoku.Seed.Analysis.Real.Sqrt
import Tengoku.Seed.LinearAlgebra.Matrix.NonsingularInverse
import Tengoku.Seed.Tactic.FieldSimp
import Tengoku.Seed.Tactic.FinCases
import Tengoku.Seed.Tactic.Linarith
import Tengoku.Seed.Tactic.Positivity
import Tengoku.Seed.Tactic.Ring

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Two signed covariance slots

The finite-dimensional algebra underlying Lemma 8.7 and equation (29) of the
candidate manuscript. In the orthonormal `(N,K)` coordinates, the two normalized
columns are `(-a,-b)` and `(-a,b)`, with positive column scales. A target `(-m,t)`
lies strictly between them precisely when `|a*t| < b*m`.

The actual integrated columns in the manuscript include approximation errors.
This file does not identify those columns with the exact model, or prove the
Gaussian, parameter-derivative, or flat-edge estimates.
-/

noncomputable section

namespace NavierStokes.Covariance

open Matrix

/-- The two columns, with their individual positive size factors.-/
def signedMatrix (a b scaleMinus scalePlus : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-a * scaleMinus, -a * scalePlus;
     -b * scaleMinus,  b * scalePlus]

/-- The stress target in normal and transverse coordinates.-/
def target (m t : ℝ) : Fin 2 → ℝ := ![-m, t]

/-- Explicit squared amplitudes for the two signed slots.-/
def coefficients (a b scaleMinus scalePlus m t : ℝ) : Fin 2 → ℝ :=
  ![(b * m - a * t) / (2 * a * b * scaleMinus),
    (b * m + a * t) / (2 * a * b * scalePlus)]

/--
@isnad1 id=eq.0h4v.s6.1ced73a57ee6 from=translated src=- shape=632f76ce vocab=2db8a4d3
-/
theorem determinant_formula (a b scaleMinus scalePlus : ℝ) :
    (signedMatrix a b scaleMinus scalePlus).det =
      -(2 * a * b * scaleMinus * scalePlus) := by
  simp [signedMatrix, Matrix.det_fin_two]
  ring

/--
@isnad1 id=lt.4h4v.s6.38100215cd71 from=translated src=- shape=2f11ff73 vocab=cc241cd8
-/
theorem determinant_neg {a b scaleMinus scalePlus : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hMinus : 0 < scaleMinus) (hPlus : 0 < scalePlus) :
    (signedMatrix a b scaleMinus scalePlus).det < 0 := by
  rw [determinant_formula]
  have : 0 < 2 * a * b * scaleMinus * scalePlus := by positivity
  linarith

/--
@isnad1 id=ne.4h4v.s6.699ff11da722 from=translated src=- shape=0f6301e2 vocab=cc241cd8
-/
theorem determinant_ne_zero {a b scaleMinus scalePlus : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hMinus : 0 < scaleMinus) (hPlus : 0 < scalePlus) :
    (signedMatrix a b scaleMinus scalePlus).det ≠ 0 :=
  ne_of_lt (determinant_neg ha hb hMinus hPlus)

/-- The explicit coefficients solve the two covariance equations exactly.
@isnad1 id=eq.4h6v.s6.3b901aaeb625 from=translated src=- shape=bcd3ab95 vocab=7922a2b7
-/
theorem reconstruct {a b scaleMinus scalePlus : ℝ} (m t : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hMinus : scaleMinus ≠ 0) (hPlus : scalePlus ≠ 0) :
    (signedMatrix a b scaleMinus scalePlus).mulVec
      (coefficients a b scaleMinus scalePlus m t) = target m t := by
  ext i
  fin_cases i <;>
    simp [signedMatrix, coefficients, target, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;>
    field_simp <;> ring

/-- Thus the explicit formula is the matrix inverse applied to the stress.
@isnad1 id=eq.4h6v.s7.cd0c6aa4f192 from=translated src=- shape=f8b1848f vocab=10124b14
-/
theorem inverse_formula {a b scaleMinus scalePlus : ℝ} (m t : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hMinus : 0 < scaleMinus) (hPlus : 0 < scalePlus) :
    (signedMatrix a b scaleMinus scalePlus)⁻¹.mulVec (target m t) =
      coefficients a b scaleMinus scalePlus m t := by
  have hdet : IsUnit (signedMatrix a b scaleMinus scalePlus).det :=
    isUnit_iff_ne_zero.mpr (determinant_ne_zero ha hb hMinus hPlus)
  rw [← reconstruct m t (ne_of_gt ha) (ne_of_gt hb)
    (ne_of_gt hMinus) (ne_of_gt hPlus)]
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/--
@isnad1 id=eq.5h7v.s7.de8268ddad92 from=translated src=- shape=96adc233 vocab=457b0f3a
-/
theorem solution_unique {a b scaleMinus scalePlus m t : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hMinus : 0 < scaleMinus) (hPlus : 0 < scalePlus)
    (y : Fin 2 → ℝ)
    (hy : (signedMatrix a b scaleMinus scalePlus).mulVec y = target m t) :
    y = coefficients a b scaleMinus scalePlus m t := by
  have hdet : IsUnit (signedMatrix a b scaleMinus scalePlus).det :=
    isUnit_iff_ne_zero.mpr (determinant_ne_zero ha hb hMinus hPlus)
  calc
    y = (signedMatrix a b scaleMinus scalePlus)⁻¹.mulVec
        ((signedMatrix a b scaleMinus scalePlus).mulVec y) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = (signedMatrix a b scaleMinus scalePlus)⁻¹.mulVec (target m t) := by rw [hy]
    _ = coefficients a b scaleMinus scalePlus m t :=
      inverse_formula m t ha hb hMinus hPlus

/-- A strict geometric cone condition makes both squared amplitudes positive.
@isnad1 id=lt.5h7v.s6.76a037f60f86 from=translated src=- shape=91965aaf vocab=6e229691
-/
theorem coefficients_pos {a b scaleMinus scalePlus m t : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hMinus : 0 < scaleMinus) (hPlus : 0 < scalePlus)
    (hcone : |a * t| < b * m) :
    ∀ i, 0 < coefficients a b scaleMinus scalePlus m t i := by
  have hc := abs_lt.mp hcone
  intro i
  fin_cases i
  · change 0 < (b * m - a * t) / (2 * a * b * scaleMinus)
    exact div_pos (by linarith) (by positivity)
  · change 0 < (b * m + a * t) / (2 * a * b * scalePlus)
    exact div_pos (by linarith) (by positivity)

/-- The same strict cone condition is necessary as well as sufficient.
@isnad1 id=iff.4h6v.s6.7c3666e6fdd1 from=translated src=- shape=d49fad7b vocab=6e229691
-/
theorem coefficients_pos_iff {a b scaleMinus scalePlus m t : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hMinus : 0 < scaleMinus) (hPlus : 0 < scalePlus) :
    (∀ i, 0 < coefficients a b scaleMinus scalePlus m t i) ↔ |a * t| < b * m := by
  constructor
  · intro hy
    have hm : 0 < 2 * a * b * scaleMinus := by positivity
    have hp : 0 < 2 * a * b * scalePlus := by positivity
    have hnMinus : 0 < b * m - a * t :=
      (div_pos_iff_of_pos_right hm).mp (by simpa [coefficients] using hy 0)
    have hnPlus : 0 < b * m + a * t :=
      (div_pos_iff_of_pos_right hp).mp (by simpa [coefficients] using hy 1)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · exact coefficients_pos ha hb hMinus hPlus

/-- The primary velocity amplitudes are positive square roots of the solve.-/
def amplitudes (a b scaleMinus scalePlus m t : ℝ) : Fin 2 → ℝ :=
  fun i => Real.sqrt (coefficients a b scaleMinus scalePlus m t i)

/--
@isnad1 id=lt.5h7v.s6.9509d44169ed from=translated src=- shape=91965aaf vocab=49e90375
-/
theorem amplitudes_pos {a b scaleMinus scalePlus m t : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hMinus : 0 < scaleMinus) (hPlus : 0 < scalePlus)
    (hcone : |a * t| < b * m) :
    ∀ i, 0 < amplitudes a b scaleMinus scalePlus m t i := by
  intro i
  exact Real.sqrt_pos.mpr (coefficients_pos ha hb hMinus hPlus hcone i)

/--
@isnad1 id=eq.5h6v.s7.119ff7f8b66b from=translated src=- shape=0aea4e18 vocab=5524f205
-/
theorem amplitudes_sq {a b scaleMinus scalePlus m t : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hMinus : 0 < scaleMinus) (hPlus : 0 < scalePlus)
    (hcone : |a * t| < b * m) :
    (fun i => (amplitudes a b scaleMinus scalePlus m t i) ^ 2) =
      coefficients a b scaleMinus scalePlus m t := by
  funext i
  exact Real.sq_sqrt (le_of_lt (coefficients_pos ha hb hMinus hPlus hcone i))

/-- Squared positive velocity amplitudes reproduce the exact model covariance.
@isnad1 id=eq.5h6v.s7.18bdf622618e from=translated src=- shape=58d564ad vocab=acb52df4
-/
theorem reconstruct_from_amplitudes {a b scaleMinus scalePlus m t : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hMinus : 0 < scaleMinus) (hPlus : 0 < scalePlus)
    (hcone : |a * t| < b * m) :
    (signedMatrix a b scaleMinus scalePlus).mulVec
        (fun i => (amplitudes a b scaleMinus scalePlus m t i) ^ 2) = target m t := by
  rw [amplitudes_sq ha hb hMinus hPlus hcone]
  exact reconstruct m t (ne_of_gt ha) (ne_of_gt hb) (ne_of_gt hMinus) (ne_of_gt hPlus)

/-- The square-root viscosity factor and any common partition mask in (29)
produce precisely the expected factor `ε * mask^2` in covariance.
@isnad1 id=eq.6h8v.s8.7606d5a0f0b3 from=translated src=- shape=cca598f4 vocab=8aa70b6b
-/
theorem scaled_primary_covariance {a b scaleMinus scalePlus m t ε : ℝ}
    (mask : ℝ) (hε : 0 ≤ ε)
    (ha : 0 < a) (hb : 0 < b)
    (hMinus : 0 < scaleMinus) (hPlus : 0 < scalePlus)
    (hcone : |a * t| < b * m) :
    (signedMatrix a b scaleMinus scalePlus).mulVec
        (fun i => (Real.sqrt ε * amplitudes a b scaleMinus scalePlus m t i * mask) ^ 2) =
      (ε * mask ^ 2) • target m t := by
  have hsq :
      (fun i => (Real.sqrt ε * amplitudes a b scaleMinus scalePlus m t i * mask) ^ 2) =
        (ε * mask ^ 2) • (fun i => (amplitudes a b scaleMinus scalePlus m t i) ^ 2) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hε]
    ring
  rw [hsq, Matrix.mulVec_smul, reconstruct_from_amplitudes ha hb hMinus hPlus hcone]

/-- Positive normal magnitude in the manuscript's signed directions.-/
def normalMagnitude (c u : ℝ) : ℝ := -c * Real.sqrt (1 + u ^ 2)

/--
@isnad1 id=lt.1h2v.s4.3f5baed150c6 from=translated src=- shape=de502a77 vocab=681a36fa
-/
theorem normalMagnitude_pos {c u : ℝ} (hc : c < 0) : 0 < normalMagnitude c u := by
  unfold normalMagnitude
  exact mul_pos (neg_pos.mpr hc) (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg u]))

/-- The manuscript's strict ratio choice for `u_*` implies the exact cone test.
@isnad1 id=lt.2h4v.s6.84a956739318 from=translated src=- shape=27d9d11d vocab=c1058a50
-/
theorem cone_of_ratio {c u m t : ℝ} (hm : 0 < m)
    (hratio : |c * t / m| < u / Real.sqrt (1 + u ^ 2)) :
    |normalMagnitude c u * t| < u * m := by
  have hs : 0 < Real.sqrt (1 + u ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [sq_nonneg u])
  have hr : |c * t| / m < u / Real.sqrt (1 + u ^ 2) := by
    simpa only [abs_div, abs_of_pos hm] using hratio
  have hcross : |c * t| * Real.sqrt (1 + u ^ 2) < u * m :=
    (div_lt_div_iff₀ hm hs).mp hr
  calc
    |normalMagnitude c u * t| = |c * t| * Real.sqrt (1 + u ^ 2) := by
      rw [show normalMagnitude c u * t = -(c * t) * Real.sqrt (1 + u ^ 2) by
        unfold normalMagnitude
        ring]
      rw [abs_mul, abs_neg, abs_of_pos hs]
    _ < u * m := hcross

/-- The exact signed-slot model has positive primary amplitudes under the
ratio condition stated in Section 8.3. This asserts no analytic error bound.
@isnad1 id=ex.6h6v.s7.f83b731387e0 from=translated src=- shape=b104eabe vocab=7e0bb9bb
-/
theorem positive_primary {c u scaleMinus scalePlus m t : ℝ}
    (hc : c < 0) (hu : 0 < u) (hm : 0 < m)
    (hMinus : 0 < scaleMinus) (hPlus : 0 < scalePlus)
    (hratio : |c * t / m| < u / Real.sqrt (1 + u ^ 2)) :
    ∃ velocity : Fin 2 → ℝ,
      (∀ i, 0 < velocity i) ∧
      (signedMatrix (normalMagnitude c u) u scaleMinus scalePlus).mulVec
        (fun i => (velocity i) ^ 2) = target m t := by
  refine ⟨amplitudes (normalMagnitude c u) u scaleMinus scalePlus m t, ?_, ?_⟩
  · exact amplitudes_pos (normalMagnitude_pos hc) hu hMinus hPlus
      (cone_of_ratio hm hratio)
  · exact reconstruct_from_amplitudes (normalMagnitude_pos hc) hu hMinus hPlus
      (cone_of_ratio hm hratio)

end NavierStokes.Covariance
