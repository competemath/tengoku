import Tengoku.MerelyTrue.MerelyTrue.Landau.Defs
import Tengoku

/-! Tengoku change notice: this file was changed by the Tengoku factory from https://github.com/merely-true/merely-true@f4ff319d4622, `MerelyTrue/Landau/GaussianHelpers.lean`: removed 5 `#adaptation_note` / `set_option linter` line(s) (notes and linter settings: no declaration depends on them). What every declaration states is unchanged, and every proof is checked again by the kernel and by the tree's own build. -/

/-!
# Gaussian Helper Lemmas

Gaussian normalization, gradient of exponential-quadratic functions,
integrability, and related analysis lemmas used in Section 3.
-/

open Matrix Finset BigOperators Real MeasureTheory

noncomputable section


namespace VML

-- ============================================================================
-- Part 1: vGrad_exp_quadratic
-- ============================================================================

/-- The velocity gradient of exp(a + b·v + c·|v|²) equals exp(a + b·v + c·|v|²)·(b + 2c·v).
    Proved by Aristotle (Harmonic).-/
lemma vGrad_exp_quadratic (a : ℝ) (b : Fin 3 → ℝ) (c : ℝ) :
    ∀ v : Fin 3 → ℝ,
    vGrad (fun w => Real.exp (a + dotProduct b w + c * normSq w)) v =
    Real.exp (a + dotProduct b v + c * normSq v) • (b + (2 * c) • v) := by
  unfold vGrad normSq
  intro v
  ext i
  erw [ fderiv_exp ]
  norm_num [ dotProduct, Fin.sum_univ_three ]
  ring_nf
  · field_simp
    erw [ HasFDerivAt.fderiv (by
      exact HasFDerivAt.add
        (HasFDerivAt.add
          (HasFDerivAt.add
            (HasFDerivAt.add
              (HasFDerivAt.add
                (HasFDerivAt.add
                  (hasFDerivAt_const _ _)
                  (HasFDerivAt.mul
                    (hasFDerivAt_const _ _)
                    (hasFDerivAt_apply _ _)))
                (HasFDerivAt.mul
                  (hasFDerivAt_apply _ _ |> HasFDerivAt.pow <| 2)
                  (hasFDerivAt_const _ _)))
              (HasFDerivAt.mul
                (hasFDerivAt_const _ _)
                (hasFDerivAt_apply _ _)))
            (HasFDerivAt.mul
              (hasFDerivAt_const _ _)
              (hasFDerivAt_apply _ _ |> HasFDerivAt.pow <| 2)))
          (HasFDerivAt.mul
            (hasFDerivAt_const _ _)
            (hasFDerivAt_apply _ _)))
        (HasFDerivAt.mul
          (hasFDerivAt_const _ _)
          (hasFDerivAt_apply _ _ |> HasFDerivAt.pow <| 2))) ]
    ring_nf
    fin_cases i <;> simp [ Pi.single_apply ] <;> ring!
  · norm_num [ dotProduct ]
    fun_prop (disch := norm_num)

/-- Gaussian normalization: if f(v) = exp(a₀ + c₀|v|²) with c₀ < 0 and ∫f = ρ_ion,
    then f = equilibriumMaxwellian ρ_ion T with T = -1/(2c₀).
    Proved by Aristotle (project 1236b757).-/
lemma gaussian_normalization_maxwellian
    (ρ_ion a₀ c₀ : ℝ) (hρ : 0 < ρ_ion) (hc₀ : c₀ < 0)
    (f : (Fin 3 → ℝ) → ℝ)
    (hf : ∀ v, f v = Real.exp (a₀ + c₀ * normSq v))
    (hf_int : ∫ v : Fin 3 → ℝ, f v = ρ_ion) :
    ∀ v, f v = equilibriumMaxwellian ρ_ion (-1 / (2 * c₀)) v := by
  -- Proved by Aristotle (project 1236b757), adapted to standard Mathlib generalize_proofs.
  have h_m_int : ∫ v : Fin 3 → ℝ,
      Real.exp (c₀ * (normSq v)) = (Real.pi / (-c₀)) ^ ((3 : ℝ) / 2) := by
    have h_gauss : ∫ v : Fin 3 → ℝ,
        Real.exp (c₀ * normSq v) =
        (∏ i : Fin 3, ∫ v : ℝ, Real.exp (c₀ * v^2)) := by
      have h_fubini : ∫ v : Fin 3 → ℝ,
          Real.exp (c₀ * normSq v) =
          ∫ v : Fin 3 → ℝ,
          (∏ i : Fin 3, Real.exp (c₀ * (v i) ^ 2)) := by
        norm_num [ ← Real.exp_sum, normSq ]
        norm_num [ dotProduct, Fin.sum_univ_three ]
        congr
        ext
        ring_nf
      generalize_proofs at *; (
      erw [ h_fubini, ← MeasureTheory.integral_fintype_prod_eq_prod ]
      exact rfl)
    generalize_proofs at *; (
    have := integral_gaussian ( -c₀)
    simp_all [ div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm ]
    have hnn : (0 : ℝ) ≤ -(π * c₀⁻¹) := by
      have : c₀⁻¹ < 0 := inv_neg_iff.mpr hc₀
      nlinarith [Real.pi_pos]
    rw [ Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hnn ]
    norm_num )
  simp_all [ Real.exp_add, MeasureTheory.integral_const_mul ]
  intro v
  rw [ ← hf_int ]
  unfold equilibriumMaxwellian
  have hc₀_ne : c₀ ≠ 0 := ne_of_lt hc₀
  have h_eq : 2 * Real.pi * (-1 / (2 * c₀)) = Real.pi / (-c₀) := by field_simp
  rw [h_eq]
  have h_rpow_ne : (Real.pi / (-c₀)) ^ ((3 : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos (by
      exact div_pos Real.pi_pos (neg_pos.mpr hc₀)) _)
  rw [mul_div_assoc, div_self h_rpow_ne, mul_one]
  congr 1; field_simp

/-- Smoothness of velocity gradient: if g is smooth, so is vGrad g.-/
lemma analysis_vGrad_smooth
    (g : (Fin 3 → ℝ) → ℝ) (hg : ContDiff ℝ 3 g) :
    ContDiff ℝ 2 (fun v => vGrad g v) := by
  -- Proved by Aristotle (Harmonic)
  refine contDiff_pi.2 fun i => ?_
  apply_rules [ ContDiff.fderiv_apply, contDiff_id, contDiff_const ]
  fun_prop (disch := solve_by_elim)
  norm_num

/-- Gap 12: (v · a) |v|² = 0 for all v ∈ ℝ³ implies a = 0.
    Choose v = t eᵢ, divide by t³, let t → ∞.
    Reference: Step in the proof of Lemma 14 (lem:T_constant).-/
lemma cubic_coeff_zero (a : Fin 3 → ℝ) (h : ∀ v, dotProduct v a * normSq v = 0) :
    a = 0 := by
  -- Proved by Aristotle (Harmonic)
  ext j
  by_contra h_a_nonzero
  specialize h (Pi.single j 1)
  simp_all [Fin.sum_univ_three, dotProduct]
  fin_cases j <;> simp_all [VML.normSq]

/-- Gap 15: Maximum principle for the Poisson–Boltzmann equation on T³.
    If T∞ Δ(log n) = n - ρ_ion with T∞ > 0 and n > 0, then n ≡ ρ_ion.
    At the maximum of n: Δ(log n) ≤ 0 → n ≤ ρ_ion.
    At the minimum: Δ(log n) ≥ 0 → n ≥ ρ_ion.
    Reference: Proof of Lemma 21 (lem:density_constant).-/
lemma poisson_boltzmann_max_principle
    (X : Type*) [Nonempty X]
    (n : X → ℝ) (ρ_ion T_infty : ℝ)
    (laplacian : (X → ℝ) → X → ℝ)
    (_hn_pos : ∀ x, 0 < n x) (hT : 0 < T_infty) (_hρ : 0 < ρ_ion)
    -- PB equation: T∞ Δ(log n) = n - ρ_ion
    (hPB : ∀ x, T_infty * laplacian (Real.log ∘ n) x = n x - ρ_ion)
    -- Maximum principle: n attains its max and min (compactness)
    (x_max : X) (hmax : ∀ x, n x ≤ n x_max)
    (x_min : X) (hmin : ∀ x, n x_min ≤ n x)
    -- At a maximum of n, Δ(log n) ≤ 0 (second derivative test)
    (hmax_lapl : laplacian (Real.log ∘ n) x_max ≤ 0)
    -- At a minimum of n, Δ(log n) ≥ 0
    (hmin_lapl : 0 ≤ laplacian (Real.log ∘ n) x_min) :
    ∀ x, n x = ρ_ion := by
  -- Proved by Aristotle (Harmonic)
  have h_eq : n x_max = ρ_ion ∧ n x_min = ρ_ion := by
    constructor <;> nlinarith [hPB x_max, hPB x_min, hmax x_min, hmin x_max]
  exact fun x => le_antisymm (by linarith [hmax x]) (by linarith [hmin x])

end VML
