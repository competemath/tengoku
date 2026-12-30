import Tengoku.MerelyTrue.MerelyTrue.Landau.Defs
import Tengoku.MerelyTrue.MerelyTrue.Landau.Section2
import Tengoku.MerelyTrue.MerelyTrue.Landau.GaussianHelpers
import Tengoku

/-! Tengoku change notice: this file was changed by the Tengoku factory from https://github.com/merely-true/merely-true@f4ff319d4622, `MerelyTrue/Landau/Section3Helpers.lean`: removed 5 `#adaptation_note` / `set_option linter` line(s) (notes and linter settings: no declaration depends on them). What every declaration states is unchanged, and every proof is checked again by the kernel and by the tree's own build. -/

/-!
# Helper Lemmas for Section 3

Gaussian normalization, gradient of exponential-quadratic functions, Maxwellian
characterization, and derivative bounds used in the nullspace analysis of the
Landau operator.
-/

open Matrix Finset BigOperators Real MeasureTheory

noncomputable section


namespace VML

/-- Flux factoring: f(w)∇f(v) - f(v)∇f(w) = f(v)f(w)(∇logf(v) - ∇logf(w)).
@isnad1 id=eq.1h3v.s8.1f7c5ac26249 from=translated src=- shape=38ec757f vocab=b76937b7
-/
lemma analysis_fluxFactor
    (f : (Fin 3 → ℝ) → ℝ) (hf_pos : ∀ v, 0 < f v) :
    ∀ v w, f w • vGrad f v - f v • vGrad f w =
    (f v * f w) • (vGrad (Real.log ∘ f) v - vGrad (Real.log ∘ f) w) := by
  -- Proved by Aristotle (Harmonic)
  intro v w
  have h_log_grad : ∀ (v : (Fin 3) → ℝ),
      VML.vGrad (Real.log ∘ f) v =
      (1 / f v) • VML.vGrad f v := by
    intro v
    ext i
    by_cases H : DifferentiableAt ℝ f v <;> simp_all [VML.vGrad, fderiv_apply_one_eq_deriv]
    ring_nf
    · erw [ fderiv_comp ] <;> norm_num [ H, ne_of_gt (hf_pos v) ]; ring
    · rw [ fderiv_zero_of_not_differentiableAt ]
      · rw [ fderiv_zero_of_not_differentiableAt H ] ; norm_num
      · exact fun h => H <| by
          simpa [ Real.exp_log (hf_pos _) ] using
            h.exp.congr_of_eventuallyEq
            (by filter_upwards [] using fun _ => by simp [Real.exp_log (hf_pos _)])
  simp only [h_log_grad, smul_sub]
  ext i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hfv := ne_of_gt (hf_pos v)
  have hfw := ne_of_gt (hf_pos w)
  field_simp

/-- Scalar factors through mulVec and dotProduct:
    y ⬝ (A *ᵥ (c • y)) = c * (y ⬝ (A *ᵥ y)).
@isnad1 id=eq.0h4v.s9.61d8c6e77b77 from=translated src=- shape=6216aebb vocab=91860ea9
-/
lemma analysis_scalarFactor
    (Ψ : ℝ → ℝ) (f : (Fin 3 → ℝ) → ℝ) :
    ∀ v w, dotProduct (vGrad (Real.log ∘ f) v - vGrad (Real.log ∘ f) w)
      (mulVec (landauMatrix Ψ (v - w))
        ((f v * f w) • (vGrad (Real.log ∘ f) v - vGrad (Real.log ∘ f) w))) =
    f v * f w *
      dotProduct (vGrad (Real.log ∘ f) v - vGrad (Real.log ∘ f) w)
        (mulVec (landauMatrix Ψ (v - w))
          (vGrad (Real.log ∘ f) v - vGrad (Real.log ∘ f) w)) := by
  -- Proved by Aristotle (Harmonic)
  intro v w
  simp only [dotProduct, Matrix.mulVec, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_three]; ring

/-- Nonneg double integral zero → pointwise zero.
@isnad1 id=eq.5h3v.s9.1e22bfe38c02 from=translated src=- shape=4a18cd9e vocab=d7a3ca94
-/
lemma analysis_nonneg_dbl_zero
    (g : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (hnn : ∀ v w, 0 ≤ g v w)
    (hcont : Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => g p.1 p.2))
    (hint_inner : ∀ v, Integrable (g v))
    (hint_outer : Integrable (fun v => ∫ w, g v w))
    (hint : (∫ v, ∫ w, g v w) = 0) :
    ∀ v w, g v w = 0 := by
  -- Proved by Aristotle (Harmonic)
  have h_fubini : ∫ v, (∫ w, g v w) = 0 := hint
  rw [ MeasureTheory.integral_eq_zero_iff_of_nonneg_ae ] at h_fubini
  · have h_zero_ae : ∀ᵐ v ∂MeasureTheory.volume, ∀ w, g v w = 0 := by
      filter_upwards [ h_fubini ] with v hv w
      contrapose! hv
      simp_all [ ne_of_gt, MeasureTheory.integral_pos_iff_support_of_nonneg_ae ]
      rw [ MeasureTheory.integral_eq_zero_iff_of_nonneg_ae ]
      · obtain ⟨ε, hε⟩ : ∃ ε > 0, ∀ w', dist w' w < ε → g v w' ≠ 0 := by
          exact Metric.mem_nhds_iff.mp
            (hcont.continuousAt.comp
              (continuousAt_const.prodMk continuousAt_id)
            |> fun h => h.eventually_ne hv)
            |> fun ⟨ ε, εpos, hε ⟩ =>
              ⟨ ε, εpos, fun w' hw' => hε <| by simpa using hw' ⟩
        exact ne_of_gt (lt_of_lt_of_le
          (by simpa using (Metric.measure_ball_pos _ _ hε.1))
          (MeasureTheory.measure_mono
            (show { a : Fin 3 → ℝ | ¬g v a = 0 } ⊇ Metric.ball w ε
              from fun x hx => hε.2 x hx)))
      · exact Filter.Eventually.of_forall fun x => hnn v x
      · exact hint_inner v
    intro v w
    by_contra h_nonzero
    push Not at h_nonzero
    obtain ⟨U, hU_open, hU_v, hU_nonzero⟩ :
        ∃ U : Set (Fin 3 → ℝ),
        IsOpen U ∧ v ∈ U ∧ ∀ u ∈ U, g u w ≠ 0 := by
      exact ⟨ { u | g u w ≠ 0 },
        isOpen_ne.preimage
          (show Continuous fun u => g u w from hcont.comp (continuous_id.prodMk continuous_const) ),
        h_nonzero, fun u hu => hu ⟩
    exact absurd h_zero_ae (ne_of_gt (lt_of_lt_of_le
      (by exact (hU_open.measure_pos
        (MeasureTheory.MeasureSpace.volume) ⟨ v, hU_v ⟩))
      (MeasureTheory.measure_mono
        (show U ⊆ { a : Fin 3 → ℝ | ¬∀ w : Fin 3 → ℝ, g a w = 0 }
          from fun u hu => fun h => hU_nonzero u hu <| h w))))
  · exact Filter.Eventually.of_forall fun v => MeasureTheory.integral_nonneg fun w => hnn v w
  · exact hint_outer

-- ============================================================================
-- Polynomial Extraction Lemmas
--
-- These pure algebra lemmas extract coefficient equations from polynomial
-- identities that hold for all v ∈ ℝ³.
-- ============================================================================

/-- Polynomial cubic extraction: cubic part of a vanishing polynomial vanishes.
    Proved by Aristotle (Harmonic).
@isnad1 id=eq.1h5v.s7.308cdd521f89 from=translated src=- shape=3d4dd790 vocab=9dd434fd
-/
lemma poly_cubic_extraction
    (d_c : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ) (d_lin : Fin 3 → ℝ) (C : ℝ)
    (h : ∀ v : Fin 3 → ℝ,
      dotProduct v d_c * normSq v +
      (∑ i : Fin 3, ∑ j : Fin 3, v i * v j * K i j) +
      dotProduct v d_lin + C = 0) :
    ∀ v : Fin 3 → ℝ, dotProduct v d_c * normSq v = 0 := by
  intro v
  by_contra h_nonzero
  have hv : v ⬝ᵥ d_c * normSq v ≠ 0 := h_nonzero
  have h_poly_zero : ∀ t : ℝ, (t • v) ⬝ᵥ d_c * normSq (t • v) +
      ∑ i, ∑ j, (t • v i) * (t • v j) * (K i j) +
      (t • v) ⬝ᵥ d_lin + C = 0 := fun t => h _
  simp [normSq] at h_poly_zero
  have h_cubic_zero : ∀ t : ℝ, t^3 * (v ⬝ᵥ d_c * (v ⬝ᵥ v)) +
      t^2 * (∑ i, ∑ j, (v i) * (v j) * (K i j)) +
      t * (v ⬝ᵥ d_lin) + C = 0 := by
    convert h_poly_zero using 2
    ring_nf
    simp [ Fin.sum_univ_three ]
    ring
  have h_coeff_zero : v ⬝ᵥ d_c * (v ⬝ᵥ v) = 0 := by
    linarith [ h_cubic_zero ( -2), h_cubic_zero ( -1), h_cubic_zero 0,
               h_cubic_zero 1, h_cubic_zero 2 ]
  exact h_nonzero (by simpa [normSq] using h_coeff_zero)

/-- Polynomial quadratic extraction: Killing equation from vanishing quadratic form.
    Proved by Aristotle (Harmonic).
@isnad1 id=eq.1h3v.s7.4e8d160373c3 from=translated src=- shape=2e3f311c vocab=32375024
-/
lemma poly_killing_extraction
    (K : Fin 3 → Fin 3 → ℝ)
    (h : ∀ v : Fin 3 → ℝ,
      (∑ i : Fin 3, ∑ j : Fin 3, v i * v j * K i j) = 0) :
    ∀ i j : Fin 3, K i j + K j i = 0 := by
  intros i j
  have h_diff : ∑ k, ∑ l, (if k = i then 1 else 0) * (if l = j then 1 else 0) * K k l +
      ∑ k, ∑ l, (if k = j then 1 else 0) * (if l = i then 1 else 0) * K k l = 0 := by
    convert h (fun x => if x = i then 1 else if x = j then 1 else 0) using 1
    simp [Fin.sum_univ_three]; ring_nf
    fin_cases i <;> fin_cases j <;> simp
    all_goals
      have := h (fun i => if i = 0 then 1 else 0)
      have := h (fun i => if i = 1 then 1 else 0)
      have := h (fun i => if i = 2 then 1 else 0)
      simp_all [Fin.sum_univ_three]
    · ring
    · ring
    · ring
  simp_all [Fin.sum_univ_three]

/-- Polynomial linear extraction: coefficients of vanishing linear polynomial vanish.
    Proved by Aristotle (Harmonic).
@isnad1 id=and.1h2v.s6.4b4eb34eba1b from=translated src=- shape=997c50d1 vocab=df5dc15b
-/
lemma poly_linear_extraction
    (d : Fin 3 → ℝ) (C : ℝ)
    (h : ∀ v : Fin 3 → ℝ, dotProduct v d + C = 0) :
    d = 0 ∧ C = 0 := by
  constructor
  <;> have := h 0
  <;> have := h (fun i => if i = 0 then 1 else 0)
  <;> have := h (fun i => if i = 1 then 1 else 0)
  <;> have := h (fun i => if i = 2 then 1 else 0)
  <;> simp_all [Fin.sum_univ_three, dotProduct]
  exact funext fun i => by fin_cases i <;> assumption

-- ============================================================================
-- Analytical Gap Lemmas (proved using axioms above)
--
-- Each lemma uses standard analytical axioms declared above to bridge
-- the gap between Lean's Mathlib and the required analysis.
-- ============================================================================

/-- Gap 1-3 combined: Score function identity for the entropy dissipation formula.
    D(f) = -(1/2) ∫∫ f(v)f(w) ⟨Δ, A(v-w) Δ⟩ where Δ = ∇log f(v) - ∇log f(w).
    Derived from: IBP (Gap 1) + Fubini+symmetrization (Gap 2) + score substitution (Gap 3).
    Reference: Proof of Lemma 5 (lem:entropy_dissipation).
@isnad1 id=eq.3h2v.s10.33ecb5d2acac from=translated src=- shape=5c3a8801 vocab=05a40465
-/
lemma entropy_score_form (Ψ : ℝ → ℝ) (f : (Fin 3 → ℝ) → ℝ)
    (hf_pos : ∀ v, 0 < f v) (hf_smooth : ContDiff ℝ 3 f)
    (hSWF : ∫ v, LandauOperator Ψ f v * (Real.log ∘ f) v =
      -(1 / 2) * ∫ v, ∫ w, dotProduct (vGrad (Real.log ∘ f) v - vGrad (Real.log ∘ f) w)
        (mulVec (landauMatrix Ψ (v - w))
          (f w • vGrad f v - f v • vGrad f w))) :
    entropyDissipation Ψ f =
    -(1 / 2) * ∫ v, ∫ w, PSDIntegrand Ψ f v w := by
  unfold entropyDissipation
  simp_rw [show ∀ v, Real.log (f v) = (Real.log ∘ f) v from fun _ => rfl]
  rw [hSWF]
  unfold PSDIntegrand
  simp_rw [analysis_fluxFactor f hf_pos, analysis_scalarFactor]

/-- Gap 4: Non-negativity of the PSD-weighted double integral.
    Since f > 0, Ψ ≥ 0, and Yᵀ A(z) Y ≥ 0 (Lemma 2), the integrand is
    non-negative, so the double integral is non-negative.
    Reference: Step in the proof of Theorem 3 (thm:H_theorem).
@isnad1 id=le.2h2v.s9.746af96de5db from=translated src=- shape=da5f68fa vocab=8de3f3eb
-/
lemma psd_weighted_integral_nonneg (Ψ : ℝ → ℝ) (f : (Fin 3 → ℝ) → ℝ)
    (hΨ : ∀ r, 0 ≤ Ψ r) (hf_pos : ∀ v, 0 < f v) :
    0 ≤ ∫ v, ∫ w, f v * f w *
      dotProduct (vGrad (Real.log ∘ f) v - vGrad (Real.log ∘ f) w)
        (mulVec (landauMatrix Ψ (v - w))
          (vGrad (Real.log ∘ f) v - vGrad (Real.log ∘ f) w)) := by
  -- Proved by Aristotle (Harmonic). Integrand is nonneg (f>0, PSD quadratic form).
  exact integral_nonneg fun v => integral_nonneg fun w =>
    mul_nonneg (le_of_lt (mul_pos (hf_pos v) (hf_pos w)))
      (landauMatrix_posSemidef (hΨ (eucNorm (v - w))) _)

/-- Gap 5: D(f) = 0 forces the PSD quadratic form integrand to vanish pointwise.
    From D(f) = 0, the entropy dissipation formula, f > 0, and continuity:
    the non-negative integrand integrates to zero, hence vanishes pointwise.
    Reference: Step in the proof of Lemma 6 (lem:D_zero_functional_eq).
@isnad1 id=eq.8h4v.s10.27a77cef5909 from=translated src=- shape=d6d4967b vocab=d3af6c44
-/
lemma entropy_zero_quadform_zero (Ψ : ℝ → ℝ) (f : (Fin 3 → ℝ) → ℝ)
    (hΨ : ∀ r, 0 < Ψ r) (hf_pos : ∀ v, 0 < f v)
    (hf_smooth : ContDiff ℝ 3 f)
    (hD : entropyDissipation Ψ f = 0)
    -- Analytical interface hypotheses:
    -- Score form identity (from IBP + Fubini + score substitution)
    (hScoreForm : entropyDissipation Ψ f =
      -(1 / 2) * ∫ v, ∫ w, PSDIntegrand Ψ f v w)
    -- PSD integrand properties (continuity + integrability for nonneg_dbl_zero)
    (hPSD_cont : Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      PSDIntegrand Ψ f p.1 p.2))
    (hPSD_inner : ∀ v, Integrable (PSDIntegrand Ψ f v))
    (hPSD_outer : Integrable (fun v => ∫ w, PSDIntegrand Ψ f v w))
    (v w : Fin 3 → ℝ) :
    dotProduct
      (vGrad (Real.log ∘ f) v - vGrad (Real.log ∘ f) w)
      (mulVec (landauMatrix Ψ (v - w))
        (vGrad (Real.log ∘ f) v - vGrad (Real.log ∘ f) w)) = 0 := by
  -- D=0 + score form → ∫∫ PSDIntegrand = 0
  have h_int_zero : ∫ v, ∫ w, PSDIntegrand Ψ f v w = 0 := by linarith [hScoreForm ▸ hD]
  -- nonneg + continuous + integrable + integral=0 → pointwise = 0
  have h_pw := analysis_nonneg_dbl_zero (PSDIntegrand Ψ f) (fun v w =>
    show 0 ≤ PSDIntegrand Ψ f v w from
      mul_nonneg (le_of_lt (mul_pos (hf_pos v) (hf_pos w)))
        (landauMatrix_posSemidef (le_of_lt (hΨ (eucNorm (v - w)))) _))
    hPSD_cont hPSD_inner hPSD_outer h_int_zero v w
  -- PSDIntegrand = 0 with f(v)*f(w) > 0 → quadratic form = 0
  have := h_pw
  unfold PSDIntegrand at this
  nlinarith [mul_pos (hf_pos v) (hf_pos w)]

end VML
