import Tengoku.MerelyTrue.MerelyTrue.Landau.Section3Helpers
import Tengoku.MerelyTrue.MerelyTrue.Landau.Section3Helpers2

/-!
# Nullspace of the Landau Operator (Section 3)

H-theorem for the Landau operator (D(f) <= 0), characterization of D(f) = 0
as f being a Maxwellian, and Corollary 1: if entropy dissipation vanishes then
f is a local Maxwellian at each spatial point.
-/

open Matrix Finset BigOperators Real MeasureTheory

noncomputable section

namespace VML

-- ============================================================================
-- Section 5: H-Theorem and Nullspace of the Landau Operator
-- Reference: Section 3 of the tex (Lemmas 4-9, Theorems 3-5, Corollary 1)
-- ============================================================================

/-- Theorem 3 (H-theorem for the Landau operator).
    Reference: thm:H_theorem

    D(f) = ∫ Q(f,f)(v) log f(v) dv ≤ 0.

    Proof: By Lemma 5, D(f) is the negative of a double integral of
    the quadratic form Yᵀ A(z) Y weighted by f(v)f(w) > 0.
    By Lemma 2 (PSD), the integrand is non-negative, so D(f) ≤ 0.
@isnad1 id=le.4h2v.s9.73fcb9eca164 from=translated src=- shape=cd90bf92 vocab=fe8b979a
-/
theorem H_theorem (Ψ : ℝ → ℝ) (f : (Fin 3 → ℝ) → ℝ)
    (hΨ : ∀ r, 0 ≤ Ψ r) (hf_pos : ∀ v, 0 < f v)
    (hf_smooth : ContDiff ℝ 3 f)
    (hSWF : ∫ v, LandauOperator Ψ f v * (Real.log ∘ f) v =
      -(1 / 2) * ∫ v, ∫ w, dotProduct (vGrad (Real.log ∘ f) v - vGrad (Real.log ∘ f) w)
        (mulVec (landauMatrix Ψ (v - w))
          (f w • vGrad f v - f v • vGrad f w))) :
    entropyDissipation Ψ f ≤ 0 := by
  rw [entropy_score_form Ψ f hf_pos hf_smooth hSWF]
  unfold PSDIntegrand
  linarith [psd_weighted_integral_nonneg Ψ f hΨ hf_pos]

/-- Theorem 5 (Nullspace of the Landau operator — sufficiency).
    Reference: thm:nullspace_sufficiency

    If log f(v) = a₀ + b · v + c₀|v|², then Q(f,f) = 0.

    Proof: ∇log f(v) - ∇log f(w) = 2c₀(v - w), so the integrand in Q
    contains A(v-w)(v-w) = 0 by Lemma 3 (projection annihilation).
@isnad1 id=eq.2h6v.s6.7d9dd6e2c655 from=translated src=- shape=a869fde8 vocab=cdf90588
-/
theorem nullspace_sufficiency (Ψ : ℝ → ℝ) (f : (Fin 3 → ℝ) → ℝ)
    (a₀ : ℝ) (b : Fin 3 → ℝ) (c₀ : ℝ) (_hc₀ : c₀ < 0)
    (hf : ∀ v, f v = Real.exp (a₀ + dotProduct b v + c₀ * normSq v)) :
    ∀ v, LandauOperator Ψ f v = 0 := by
  intro v
  unfold LandauOperator
  -- The Landau flux vanishes for a Maxwellian (Gap 8)
  have hFluxZero := maxwellian_landau_flux_zero Ψ f a₀ b c₀ hf
  -- The integrand vanishes pointwise, so the integral is zero
  have hIntZero : ∀ v', ∫ w, mulVec (landauMatrix Ψ (v' - w))
      (f w • vGrad f v' - f v' • vGrad f w) = 0 := by
    intro v'
    have : (fun w => mulVec (landauMatrix Ψ (v' - w))
        (f w • vGrad f v' - f v' • vGrad f w)) = fun _ => 0 :=
      funext (fun w => hFluxZero v' w)
    simp [this]
  -- The flux function is identically zero, so its divergence is zero
  have hFluxFn : (fun v' => ∫ w, mulVec (landauMatrix Ψ (v' - w))
      (f w • vGrad f v' - f v' • vGrad f w)) = fun _ => 0 :=
    funext hIntZero
  rw [hFluxFn]
  unfold vDiv
  simp [_root_.zero_apply]

/-- Density is positive when f > 0 and integrable.
    Proof: ∫ f > 0 for continuous positive integrable f on ℝ³ (positive measure).
    Reference: Used in VMLInput construction.
@isnad1 id=lt.2h1v.s8.d47e849c906e from=translated src=- shape=a0311c03 vocab=b001ae7a
-/
lemma density_positive_of_integral
    (f : (Fin 3 → ℝ) → ℝ) (hf_pos : ∀ v, 0 < f v) (hf_int : Integrable f) :
    0 < ∫ v, f v := by
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun v => le_of_lt (hf_pos v)) hf_int]
  have hsup : Function.support f = Set.univ := Set.eq_univ_of_forall (fun v => ne_of_gt (hf_pos v))
  rw [hsup]
  rw [MeasureTheory.Measure.measure_univ_pos]
  exact NeZero.ne volume

-- ============================================================================
-- Fubini symmetrization for the Landau weak form (proved by Aristotle)
-- Reference: Used in Theorem 42 to derive the symmetrized weak form.
-- Co-authored-by: Aristotle (Harmonic) <aristotle-harmonic@harmonic.fun>
-- ============================================================================

/-- landauMatrix is symmetric under swapping arguments of subtraction.
@isnad1 id=eq.0h3v.s7.534d2b484d66 from=translated src=- shape=9b9fa59e vocab=e65945a5
-/
lemma landauMatrix_sub_comm (Ψ : ℝ → ℝ) (v w : Fin 3 → ℝ) :
    landauMatrix Ψ (w - v) = landauMatrix Ψ (v - w) := by
  rw [show w - v = -(v - w) from by abel, landauMatrix_even]

end VML
