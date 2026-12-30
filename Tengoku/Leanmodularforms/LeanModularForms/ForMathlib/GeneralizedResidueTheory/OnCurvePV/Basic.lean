/-
Copyright (c) 2024. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.GeneralizedResidueTheory.PVInfrastructure.UniformStepBound
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.GeneralizedResidueTheory.Residue

/-!
# On-Curve Principal Value: General Infrastructure

General PV convergence machinery for piecewise C¹ curves: dyadic PV limits,
measurability of cutout integrands, arc angle injectivity, CPV avoidance
and concatenation lemmas. These results work for arbitrary curves and functions.
-/
namespace Tengoku.Leanmodularforms end Tengoku.Leanmodularforms open Tengoku.Leanmodularforms
open Complex MeasureTheory Set Filter Topology
open scoped Real Interval

attribute [local instance] Classical.propDecidable

noncomputable section

/-- If the principal-value cutoff integral for the shifted curve `γ - c` converges to `L`,
then the Cauchy principal value of `1 / (z - c)` along `γ` exists.
@isnad1 id=cauchypr.1h5v.s7.f183b8a84580 from=translated src=- shape=ac228657 vocab=0ef5879f
-/
lemma _root_.Tengoku.Leanmodularforms.cpv_exists_from_shifted_tendsto (γ : ℝ → ℂ) (a b : ℝ) (c : ℂ) (L : ℂ)
    (h : Tendsto (fun ε => ∫ t in a..b, if ‖γ t - c‖ > ε
      then (γ t - c)⁻¹ * deriv (fun s => γ s - c) t else 0) (𝓝[>] 0) (𝓝 L)) :
    CauchyPrincipalValueExists' (fun z => (z - c)⁻¹) γ a b c := by
  refine ⟨L, h.congr fun ε => intervalIntegral.integral_congr fun t _ => ?_⟩
  simp [deriv_sub_const]

/-- The map `t ↦ exp (π (1 + t) / 6 · i)` is injective on the open interval `(1, 3)`.
@isnad1 id=eq.3h2v.s7.629906daba81 from=translated src=- shape=992c033d vocab=1cc32eb7
-/
lemma _root_.Tengoku.Leanmodularforms.arc_angle_injective {t t' : ℝ}
    (ht : t ∈ Set.Ioo (1:ℝ) 3) (ht' : t' ∈ Set.Ioo (1:ℝ) 3)
    (h_eq : Complex.exp (↑(Real.pi * (1 + t) / 6) * I) =
            Complex.exp (↑(Real.pi * (1 + t') / 6) * I)) :
    t = t' := by
  rw [Complex.exp_eq_exp_iff_exists_int] at h_eq
  obtain ⟨n, hn⟩ := h_eq
  have h_vals : Real.pi * (1 + t) / 6 - Real.pi * (1 + t') / 6 = 2 * Real.pi * ↑n := by
    have h2 : (↑(Real.pi * (1 + t) / 6 - Real.pi * (1 + t') / 6) : ℂ) * I =
        ↑(2 * Real.pi * ↑n) * I := by
      rw [show (↑(Real.pi * (1 + t) / 6 - Real.pi * (1 + t') / 6) : ℂ) * I =
            ↑(Real.pi * (1 + t) / 6) * I - ↑(Real.pi * (1 + t') / 6) * I by
          push_cast; ring, hn]
      push_cast
      ring
    exact_mod_cast Complex.ofReal_injective (mul_right_cancel₀ I_ne_zero h2)
  have h_diff_small : |Real.pi * (1 + t) / 6 - Real.pi * (1 + t') / 6| < Real.pi := by
    rw [abs_lt]
    constructor <;> nlinarith [Real.pi_pos, ht.1, ht.2, ht'.1, ht'.2]
  have hn0 : n = 0 := by
    by_contra h_ne
    have h1 : |(n : ℝ)| ≥ 1 := by exact_mod_cast Int.one_le_abs h_ne
    have h3 : |2 * Real.pi * (n : ℝ)| < Real.pi := by rwa [h_vals] at h_diff_small
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h3
    nlinarith [Real.pi_pos]
  rw [hn0] at h_vals
  simp only [Int.cast_zero, mul_zero] at h_vals
  nlinarith [Real.pi_ne_zero, Real.pi_pos]

/-- CPV trivially exists when the curve avoids `z₀` on `[a, b]`.
@isnad1 id=cauchypr.3h5v.s6.081d18a9c86a from=translated src=- shape=e3ea94e6 vocab=271c2f57
-/
lemma _root_.Tengoku.Leanmodularforms.cpv_avoidance (f : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) (z₀ : ℂ)
    (h_cont : ContinuousOn γ (Set.Icc a b)) (hab : a ≤ b)
    (h_avoid : ∀ t ∈ Set.Icc a b, γ t ≠ z₀) :
    CauchyPrincipalValueExists' f γ a b z₀ :=
  cauchyPrincipalValueExists'_of_avoidance h_cont hab h_avoid

/-- CPV on adjacent intervals can be concatenated (when `a ≤ b ≤ c`).
@isnad1 id=cauchypr.5h6v.s7.0a72780be17f from=translated src=- shape=6a886021 vocab=d84fc735
-/
lemma _root_.Tengoku.Leanmodularforms.cpv_concat (f : ℂ → ℂ) (γ : ℝ → ℂ) (a b c : ℝ) (z₀ : ℂ)
    (h_ab : CauchyPrincipalValueExists' f γ a b z₀)
    (h_bc : CauchyPrincipalValueExists' f γ b c z₀)
    (hab : a ≤ b) (hbc : b ≤ c)
    (h_int : ∀ ε > 0, IntervalIntegrable
        (fun t => if ε < ‖γ t - z₀‖ then f (γ t) * deriv γ t else 0) volume a c) :
    CauchyPrincipalValueExists' f γ a c z₀ :=
  let ⟨_, hL₁⟩ := h_ab
  let ⟨_, hL₂⟩ := h_bc
  ⟨_, hL₁.concat hL₂ hab hbc h_int⟩

end
-- Tengoku: root names of this library moved to Tengoku.Leanmodularforms so they do not collide with other libraries (generated)
