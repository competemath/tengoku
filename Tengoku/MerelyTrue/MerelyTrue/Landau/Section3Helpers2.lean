import Tengoku.MerelyTrue.MerelyTrue.Landau.Section3Helpers

open MeasureTheory Matrix Finset BigOperators Real

noncomputable section
namespace VML

/-- Gap 8: For a log-quadratic f = exp(a₀ + b·v + c₀|v|²), the Landau flux vanishes.
    This follows because ∇log f(v) - ∇log f(w) = 2c₀(v-w), so the flux is
    proportional to A(v-w)(v-w) = 0 by Lemma 3 (projection annihilation).
    Reference: Key step in the proof of Theorem 5 (thm:nullspace_sufficiency).
@isnad1 id=eq.1h7v.s8.e8b06cf55979 from=translated src=- shape=a06db4ea vocab=88c58434
-/
lemma maxwellian_landau_flux_zero (Ψ : ℝ → ℝ) (f : (Fin 3 → ℝ) → ℝ)
    (a₀ : ℝ) (b : Fin 3 → ℝ) (c₀ : ℝ)
    (hf : ∀ v, f v = Real.exp (a₀ + dotProduct b v + c₀ * normSq v)) :
    ∀ v w, mulVec (landauMatrix Ψ (v - w))
      (f w • vGrad f v - f v • vGrad f w) = 0 := by
  -- Proved by Aristotle (Harmonic). Full proof in gap08_aristotle.lean.
  -- Key: ∇f(v) = f(v)·(b + 2c₀v), so flux ∝ A(v-w)(v-w) = 0
  have h_grad : ∀ v : Fin 3 → ℝ, VML.vGrad f v = f v • (b + 2 * c₀ • v) := by
    unfold VML.vGrad
    rw [show f = _ from funext hf]
    intro v
    ext i
    rw [fderiv_exp]
    norm_num [dotProduct, Fin.sum_univ_three]
    ring_nf
    · unfold VML.normSq
      norm_num [Fin.sum_univ_three, dotProduct]
      ring_nf
      erw [HasFDerivAt.fderiv
        (HasFDerivAt.add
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
                (hasFDerivAt_apply _ _ |> HasFDerivAt.pow <| 2)
                (hasFDerivAt_const _ _)))
            (HasFDerivAt.mul
              (hasFDerivAt_const _ _)
              (hasFDerivAt_apply _ _)))
          (HasFDerivAt.mul
            (hasFDerivAt_apply _ _ |> HasFDerivAt.pow <| 2)
            (hasFDerivAt_const _ _)))]
      norm_num
      ring_nf
      fin_cases i <;> norm_num <;> ring_nf!
      · simp
      · simp
      · simp
    · apply_rules [DifferentiableAt.add,
        DifferentiableAt.mul, differentiableAt_id,
        differentiableAt_const]
      all_goals apply_rules [differentiableAt_pi.1, differentiableAt_id]
  intros v w
  simp [h_grad]
  convert congr_arg
    (fun x : Fin 3 → ℝ =>
      f w • f v • c₀ • (2 : ℝ) • x)
    (landauMatrix_mulVec_self Ψ (v - w)) using 1
  · ext
    norm_num
    ring_nf!
    simp [mul_assoc, mul_comm, mul_left_comm,
      Finset.mul_sum _ _ _, Matrix.mulVec, dotProduct]
    ring_nf!
  · norm_num [Algebra.smul_def]

/-- Maxwellians are in the nullspace of the Landau operator: Q(f,f) = 0.
    The flux A(v-w)[f(w)∇f(v) - f(v)∇f(w)] vanishes pointwise (because
    ∇log f is affine, so the score difference is proportional to v-w,
    which is annihilated by A(v-w)), making the integral and its divergence zero.
@isnad1 id=eq.1h3v.s5.5d4d776b88a0 from=translated src=- shape=6bbce370 vocab=02d306da
-/
lemma IsMaxwellian.landauOperator_eq_zero (Ψ : ℝ → ℝ)
    (hM : IsMaxwellian f) (v : Fin 3 → ℝ) :
    LandauOperator Ψ f v = 0 := by
  obtain ⟨a₀, b, c₀, _, hf⟩ := hM
  have hflux := maxwellian_landau_flux_zero Ψ f a₀ b c₀ hf
  unfold LandauOperator
  simp only [hflux, MeasureTheory.integral_zero]
  simp [vDiv]

end VML
