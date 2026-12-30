import Tengoku.OpenaiMath.OAI.Analysis.Fourier.HeightLayers

/-! # Deduction of the L log L theorem from a good set estimate -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology

namespace OAI

namespace FourierLLogL

def symmetricMaximal (f : Torus → ℂ) (x : Torus) : ℝ≥0∞ :=
  ⨆ N : ℕ, ENNReal.ofReal ‖symmetricPartialSum f N x‖

/--
@isnad1 id=measurab.0h1v.s5.a52a22127149 from=translated src=- shape=1e9937ac vocab=4da7b0b6
-/
theorem measurable_symmetricMaximal (f : Torus → ℂ) : Measurable (symmetricMaximal f) :=
  Measurable.iSup (fun N => (measurable_symmetricPartialSum f N).norm.ennreal_ofReal)

/--
@isnad1 id=eq.0h3v.s5.3c1e00a6fd50 from=translated src=- shape=3c10b995 vocab=90a933b5
-/
theorem symmetricMaximal_mul (f : Torus → ℂ) (c : ℂ) (x : Torus) :
    symmetricMaximal (fun y => c * f y) x = ENNReal.ofReal ‖c‖ * symmetricMaximal f x := by
  simp only [symmetricMaximal, symmetricPartialSum_const_mul, norm_mul,
    ENNReal.ofReal_mul (norm_nonneg c), ENNReal.mul_iSup]

/-- Good-set estimate. We state it at exponential heights exp d with d = 2^j.-/
def GoodBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop, ∀ (f : Torus → ℂ),
    Integrable f circleMeasure → (∫ x, ‖f x‖ ∂circleMeasure) ≤ 1 →
    (∀ᵐ x ∂circleMeasure, ‖f x‖ ≤ Real.exp ((2 : ℝ)^j)) →
    ∃ G : Set Torus, MeasurableSet G ∧
      circleMeasure Gᶜ ≤ ENNReal.ofReal (C / ((j:ℝ) + 1)^2) ∧
      (∫⁻ x in G, symmetricMaximal f x ∂circleMeasure) ≤ ENNReal.ofReal (C * (2:ℝ)^j)

/-- Transfer the good-set estimates to summable pointwise majorants for a sequence.
Finitely many terms per point may not have been bounded. We include the untransformed term
for use with approximations.
@isnad1 id=eventual.6h3v.s8.b3cb193af219 from=translated src=- shape=f611adcf vocab=fe84d6c2
-/
theorem GoodBound.ae_tail_majorant
    (hgb : GoodBound) (F : ℕ → Torus → ℂ) (w : ℕ → ℝ) (L : ℕ)
    (hF : ∀ j, Integrable (F j) circleMeasure)
    (hw : ∀ j, 0 < w j)
    (hsum : Summable (fun j => (2:ℝ)^j * w j))
    (hm : ∀ j, (∫ x, ‖F j x‖ ∂circleMeasure) ≤ w j)
    (hh : ∀ j, ∀ᵐ x ∂circleMeasure, ‖F j x‖ ≤ w j * Real.exp ((2:ℝ)^(j+L))) :
    ∀ᵐ x ∂circleMeasure, ∃ b : ℕ → ℝ, Summable b ∧ ∀ᶠ j : ℕ in atTop,
      ∀ N, ‖symmetricPartialSum (F j) N x‖ + ‖F j x‖ ≤ b j := by
  classical
  obtain ⟨C, hC, hG⟩ := hgb
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hG
  let D := L + j₀
  have hg (j : ℕ) : ∃ G : Set Torus, MeasurableSet G ∧
      circleMeasure Gᶜ ≤ ENNReal.ofReal (C / ((j:ℝ) + 1)^2) ∧
      (∫⁻ x in G, symmetricMaximal (F j) x ∂circleMeasure)
        ≤ ENNReal.ofReal (w j * (C * (2:ℝ)^(j+D))) := by
    let f (x : Torus) : ℂ := (((w j)⁻¹ : ℝ) : ℂ) * F j x
    have winv : 0 < (w j)⁻¹ := inv_pos.mpr (hw j)
    have hf (x : Torus) : ‖f x‖ = (w j)⁻¹ * ‖F j x‖ := by
      simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos winv]
    have hnorm : (∫ x, ‖f x‖ ∂circleMeasure) ≤ 1 := by
      simp_rw [hf]
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (hm j) winv.le).trans (le_of_eq (inv_mul_cancel₀ (hw j).ne'))
    have hheight : ∀ᵐ x ∂circleMeasure, ‖f x‖ ≤ Real.exp ((2:ℝ)^(j+D)) := by
      filter_upwards [hh j] with x hx
      calc
        ‖f x‖ = (w j)⁻¹ * ‖F j x‖ := hf x
        _ ≤ (w j)⁻¹ * (w j * Real.exp ((2:ℝ)^(j+L))) :=
          mul_le_mul_of_nonneg_left hx winv.le
        _ = Real.exp ((2:ℝ)^(j+L)) := by field_simp [(hw j).ne']
        _ ≤ Real.exp ((2:ℝ)^(j+D)) := Real.exp_monotone
          (pow_le_pow_right₀ (by norm_num) (by dsimp [D]; omega))
    obtain ⟨G, hs, hsize, hi⟩ := hj₀ (j+D) (by dsimp [D]; omega) f ((hF j).const_mul _) hnorm
      hheight
    refine ⟨G, hs, hsize.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
    · apply div_le_div_of_nonneg_left hC (by positivity)
      gcongr
      simp
    have heq : F j = (fun x => ((w j : ℝ) : ℂ) * f x) := by
      ext1 x
      dsimp [f]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hw j).ne',
        Complex.ofReal_one, one_mul]
    rw [heq]
    simp_rw [symmetricMaximal_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw j)]
    rw [lintegral_const_mul _ (measurable_symmetricMaximal f), ENNReal.ofReal_mul (hw j).le]
    exact mul_le_mul_right hi _
  choose G hGm hGsize hGi using hg
  have hCs : Summable (fun j : ℕ => C / ((j:ℝ)+1)^2) := by
    have hh : Summable (fun n : ℕ => 1 / ((n+1:ℕ):ℝ)^2) :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
    simpa [div_eq_mul_inv] using hh.mul_left C
  have hcompl : (∑' j, circleMeasure (G j)ᶜ) ≠ ∞ := by
    apply ne_of_lt
    refine (tsum_le_tsum hGsize).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg _ hCs]
    · exact ENNReal.ofReal_lt_top
    · intro n; positivity
  let M (j : ℕ) (x : Torus) :=
    (G j).indicator (symmetricMaximal (F j)) x + ENNReal.ofReal ‖F j x‖
  have hM (j : ℕ) : AEMeasurable (M j) circleMeasure :=
    (((measurable_symmetricMaximal _).indicator (hGm _)).aemeasurable).add
      ((hF j).norm.aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  have ht : ∫⁻ x, (∑' j, M j x) ∂circleMeasure ≠ ∞ := by
    have hhM (j : ℕ) : (∫⁻ x, M j x ∂circleMeasure)
          ≤ ENNReal.ofReal (w j * (C * (2:ℝ)^(j+D)) + w j) := by
      dsimp only [M]
      rw [lintegral_add_left ((measurable_symmetricMaximal _).indicator (hGm _)),
        lintegral_indicator (hGm j),
        ← ofReal_integral_eq_lintegral_ofReal (hF j).norm
          (ae_of_all _ fun x => norm_nonneg _),
        ENNReal.ofReal_add (by have := hw j; positivity) (hw j).le]
      exact add_le_add (hGi j) (ENNReal.ofReal_le_ofReal (hm j))
    rw [lintegral_tsum hM]
    apply ne_of_lt
    refine (tsum_le_tsum hhM).trans_lt ?_
    have hwS : Summable w := hsum.of_nonneg_of_le (fun n => (hw n).le) (fun n =>
      le_mul_of_one_le_left (hw n).le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
    have hfull : Summable (fun j => w j * (C * (2:ℝ)^(j+D)) + w j) :=
      ((hsum.mul_left (C*(2:ℝ)^D)).add hwS).congr fun n => by
        simp only [pow_add]
        ring
    rw [← ENNReal.ofReal_tsum_of_nonneg _ hfull]
    · exact ENNReal.ofReal_lt_top
    · intro n; have := hw n; positivity
  filter_upwards [ae_eventually_notMem hcompl, ae_lt_top' (AEMeasurable.tsum hM) ht] with x hx hx'
  refine ⟨fun n => (M n x).toReal, ENNReal.summable_toReal hx'.ne, ?_⟩
  filter_upwards [hx] with j hj
  intro N
  have hmn := ne_top_of_tsum_ne_top hx'.ne j
  rw [← ENNReal.toReal_ofReal
    (add_nonneg (norm_nonneg (symmetricPartialSum _ _ _)) (norm_nonneg _))]
  apply ENNReal.toReal_mono hmn
  simp only [M, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  have : x ∈ G j := by simpa using hj
  rw [Set.indicator_of_mem this]
  exact add_le_add_left (le_iSup (fun N => ENNReal.ofReal ‖symmetricPartialSum (F j) N x‖) N) _

/-- Trigonometric polynomials, as a subspace of continuous functions.-/
def trigPolys : Submodule ℂ C(Torus, ℂ) := Submodule.span ℂ (Set.range AddCircle.fourier)

/--
@isnad1 id=integrab.1h1v.s7.42ecb0ece757 from=translated src=- shape=f9aed43c vocab=b7deb2c0
-/
lemma integrable_continuous {f : Torus → ℂ} (hf : Continuous f) :
    Integrable f circleMeasure := by
  apply hf.integrable_of_hasCompactSupport
  exact IsClosed.isCompact (isClosed_tsupport f)

/--
@isnad1 id=ex.4h3v.s10.46ad2d2e2eb0 from=translated src=- shape=91066fe2 vocab=c80c6c90
-/
lemma exists_bounded_trigPoly_approx (f : Torus → ℂ)
    (hf : Integrable f circleMeasure)
    (B : ℝ) (hB : 0 < B) (hb : ∀ᵐ x ∂circleMeasure, ‖f x‖ ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : C(Torus, ℂ), p ∈ trigPolys ∧
      (∫ x, ‖f x - p x‖ ∂circleMeasure) ≤ ε ∧ ∀ x, ‖p x‖ ≤ B + 1 := by
  obtain ⟨g, hg, hgi⟩ :=
    hf.exists_boundedContinuous_integral_sub_le (show 0 < ε/4 by linarith)
  let k (x : Torus) : ℂ := (B / max B ‖g x‖) • g x
  have hk : Continuous k := by
    have h1 : Continuous fun x => max B ‖g x‖ := continuous_const.max g.continuous.norm
    exact (continuous_const.div h1 (fun x => ne_of_gt (lt_max_of_lt_left hB))).smul g.continuous
  let k' : C(Torus, ℂ) := ⟨k, hk⟩
  have hkB (x : Torus) : ‖k x‖ ≤ B := by
    have hm : 0 < max B ‖g x‖ := lt_max_of_lt_left hB
    simp only [k, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hB hm)]
    exact (mul_le_mul_of_nonneg_left (le_max_right B ‖g x‖) (div_pos hB hm).le).trans
      (div_mul_cancel₀ B hm.ne').le
  have hdk (x : Torus) (hx : ‖f x‖ ≤ B) : ‖f x - k x‖ ≤ 2 * ‖f x - g x‖ := by
    suffices H : ‖g x - k x‖ ≤ ‖f x - g x‖ by
      have hi := dist_triangle (f x) (g x) (k x)
      simp only [dist_eq_norm] at hi
      linarith
    rcases le_total ‖g x‖ B with hxg | hxg
    · simp [k, max_eq_left hxg, hB.ne']
    have hp : 0 < ‖g x‖ := hB.trans_le hxg
    have hxone : (0:ℝ) ≤ 1 - B/‖g x‖ := sub_nonneg.mpr ((div_le_one hp).mpr hxg)
    calc
      ‖g x - k x‖ = ‖((1:ℝ)-B/‖g x‖) • g x‖ := by
        rw [sub_smul, one_smul]; simp only [k, max_eq_right hxg]
      _ = ‖g x‖ - B := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hxone, sub_mul, one_mul,
          div_mul_cancel₀ B hp.ne']
      _ ≤ ‖g x‖ - ‖f x‖ := sub_le_sub_left hx _
      _ ≤ ‖f x - g x‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  have hkc : k' ∈ closure (trigPolys : Set _) := by
    change k' ∈ trigPolys.topologicalClosure
    rw [trigPolys, AddCircle.span_fourier_closure_eq_top]; trivial
  obtain ⟨p, hps, hp⟩ := Metric.mem_closure_iff.mp hkc (min 1 (ε / 2)) (by positivity)
  have hp' (x : Torus) : ‖k x - p x‖ < min 1 (ε / 2) := by
    change ‖k' x - p x‖ < _
    rw [← dist_eq_norm]
    exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist _) hp
  refine ⟨p, hps, ?_, fun x => ?_⟩
  · calc
      _ ≤ ∫ x, (2 * ‖f x - g x‖ + (ε / 2)) ∂circleMeasure := by
        apply integral_mono_ae (hf.sub (integrable_continuous p.continuous)).norm
          (((hf.sub hgi).norm.const_mul _).add (integrable_const _))
        filter_upwards [hb] with x hx
        have h1 := dist_triangle (f x) (k x) (p x)
        simp only [dist_eq_norm] at h1
        exact h1.trans (add_le_add (hdk x hx)
          ((hp' x).le.trans (min_le_right _ _)))
      _ = 2 * (∫ x, ‖f x - g x‖ ∂circleMeasure) + (ε/2) := by
        rw [integral_add (show Integrable (fun x => 2 * ‖f x - g x‖) _ from ((hf.sub hgi).norm.const_mul _)) (integrable_const _),
          integral_const_mul]; simp
      _ ≤ ε := by linarith
  · have h1 := norm_sub_norm_le (p x) (k x)
    rw [norm_sub_rev] at h1
    have h2 := ((hp' x).le.trans (min_le_left _ _))
    linarith [hkB x]

private def pad (j : ℕ) : ℝ := ((1/4:ℝ))^j

end FourierLLogL

end OAI
