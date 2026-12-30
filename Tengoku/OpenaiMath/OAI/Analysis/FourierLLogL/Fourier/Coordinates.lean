import Tengoku.OpenaiMath.OAI.Analysis.FourierLLogL.Fourier.Endpoint
/-! # Using period one in real coordinates -/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL

namespace Period

def unitInt : Set ℝ := Ico 0 1

noncomputable def μ₁ : Measure ℝ := volume.restrict unitInt

def circle (x : ℝ) : Torus := ((2 * π) * x : ℝ)

/--
@isnad1 id=measurab.0h0v.s2.14a2862c93cc from=translated src=- shape=25b03439 vocab=017ba320
-/
lemma measurable_unitInt : MeasurableSet unitInt := measurableSet_Ico

instance : IsProbabilityMeasure μ₁ := by
  constructor
  simp [μ₁, unitInt]

/--
@isnad1 id=measurab.0h0v.s5.00c4be594b43 from=translated src=- shape=54c8eceb vocab=d4ba6d7b
-/
theorem measurable_circle : Measurable circle :=
  AddCircle.measurable_mk'.comp (measurable_const.mul measurable_id)

/--
@isnad1 id=eq.0h0v.s6.ccab636f28ba from=translated src=- shape=7fe1477c vocab=b5847b53
-/
lemma map_circle_volume : Measure.map circle μ₁ = circleMeasure := by
  let t : ℝ := 2*π
  have ht : 0 < t := Real.two_pi_pos
  let φ (x : ℝ) := t*x
  have h : Measurable φ := measurable_const.mul measurable_id
  change Measure.map (((↑) : ℝ → AddCircle t) ∘ φ) μ₁ = _
  rw [← Measure.map_map AddCircle.measurable_mk' h]
  have hf : φ ⁻¹' Ico 0 (0+t) = unitInt := by
    ext x
    simp only [unitInt, mem_Ico, mem_preimage, zero_add, φ]
    constructor
    · intro ⟨hx, hy⟩; constructor <;> nlinarith
    · intro ⟨hx, hy⟩; constructor <;> nlinarith
  rw [μ₁, ← hf, ← Measure.restrict_map h measurableSet_Ico,
    Real.map_volume_mul_left ht.ne', Measure.restrict_smul,
    Measure.restrict_congr_set Ico_ae_eq_Ioc, Measure.map_smul,
    (AddCircle.measurePreserving_mk t 0).map_eq, AddCircle.volume_eq_smul_haarAddCircle,
    smul_smul, abs_of_pos (inv_pos.mpr ht), ← ENNReal.ofReal_mul (inv_pos.mpr ht).le,
    inv_mul_cancel₀ ht.ne', ENNReal.ofReal_one, one_smul]
  all_goals first
    | rfl
    | exact AddCircle.measurable_mk'.aemeasurable

/--
@isnad1 id=periodic.0h0v.s3.8569893d23a9 from=translated src=- shape=ddfd6e86 vocab=7b5df9e8
-/
lemma periodic_circle : Function.Periodic circle 1 := by
  intro x
  simp only [circle, mul_add, mul_one, AddCircle.coe_add_period]

def coord (x : Torus) : ℝ :=
  ((AddCircle.measurableEquivIco (2*π) 0 x).val) / (2*π)

/--
@isnad1 id=measurab.0h0v.s5.27253d812967 from=translated src=- shape=54c8eceb vocab=0f223117
-/
theorem measurable_coord : Measurable coord :=
  (measurable_subtypeVal.comp (AddCircle.measurableEquivIco (2*π) 0).measurable).div_const _

/--
@isnad1 id=eq.1h1v.s4.c15085829f79 from=translated src=- shape=079d6835 vocab=610df332
-/
lemma coord_circle_eq {x : ℝ} (hx : x ∈ unitInt) : coord (circle x) = x := by
  let t := (2 * π)
  have ht : (0:ℝ) < t := Real.two_pi_pos
  change (((AddCircle.equivIco t 0 ((t*x:ℝ):AddCircle t)).val) / t) = x
  have h : t * x ∈ Ico 0 (0+t) := by
    rcases hx with ⟨h1,h2⟩
    simp only [mem_Ico]
    constructor <;> nlinarith
  rw [AddCircle.equivIco_coe_eq h]
  exact mul_div_cancel_left₀ _ ht.ne'

/-- Character with cycles-per-unit real frequency.-/
def phase (u x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ↑(u*((2*π) * x)))

/--
@isnad1 id=continuo.0h1v.s4.9d5f6b36586c from=translated src=- shape=9bb0b988 vocab=ccc5e3b2
-/
lemma phase_cont (u) : Continuous (phase u) := by unfold phase; fun_prop
/--
@isnad1 id=eq.0h2v.s4.14c42adbc858 from=translated src=- shape=18e50d40 vocab=ad5ebad2
-/
lemma phase_unimod (u x) : ‖phase u x‖ = 1 := by
  simp [phase, Complex.norm_exp]

/--
@isnad1 id=eq.0h2v.s7.4911d2ff2e06 from=translated src=- shape=7fad7a6b vocab=0364aecc
-/
lemma fourier_circle (n : ℤ) (x : ℝ) : AddCircle.fourier n (circle x) = phase n x := by
  simp only [circle, fourier_of_real, phase, Complex.ofReal_mul, Complex.ofReal_intCast,
    mul_assoc]

/--
@isnad1 id=periodic.0h1v.s4.1adb2b224982 from=translated src=- shape=f77edcfe vocab=0b133405
-/
lemma phase_periodic (n : ℤ) : Function.Periodic (phase n) 1 :=
  fun x => by rw [← fourier_circle, ← fourier_circle, periodic_circle x]

def sumReal (f : ℝ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), (∫ y, f y * phase (-(k:ℤ):ℤ) y ∂μ₁) * phase k x

def maxReal (f : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ N : ℕ, ENNReal.ofReal ‖sumReal f N x‖

def RealGoodBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop, ∀ (f : ℝ → ℝ),
    Measurable f → Function.Periodic f 1 → (∀ x, 0 ≤ f x) → (∫ x, f x ∂μ₁) ≤ 1 →
    (∀ x, f x ≤ Real.exp ((2 : ℝ)^j)) →
    ∃ G : Set ℝ, MeasurableSet G ∧
      μ₁ Gᶜ ≤ ENNReal.ofReal (C / ((j:ℝ) + 1)^2) ∧
      (∫⁻ x in G, maxReal (fun y => (f y : ℂ)) x ∂μ₁) ≤ ENNReal.ofReal (C * (2:ℝ)^j)

end Period

def HasMaxCost (f : Torus → ℂ) (j : ℕ) (C : ℝ) : Prop :=
    ∃ G : Set Torus, MeasurableSet G ∧
      circleMeasure Gᶜ ≤ ENNReal.ofReal (C / ((j:ℝ) + 1)^2) ∧
      (∫⁻ x in G, symmetricMaximal f x ∂circleMeasure) ≤ ENNReal.ofReal (C * (2:ℝ)^j)

namespace Period

end Period

/--
@isnad1 id=hasmaxco.6h5v.s7.5f9409c1af22 from=translated src=- shape=0ccc6c62 vocab=d797f60c
-/
lemma HasMaxCost.add {f g : Torus → ℂ} {C D : ℝ} {j : ℕ}
    (hF : HasMaxCost f j C) (hG : HasMaxCost g j D)
    (hf : Integrable f circleMeasure) (hg : Integrable g circleMeasure)
    (hC : 0 ≤ C) (hD : 0 ≤ D) : HasMaxCost (f+g) j (C+D) := by
  obtain ⟨F, hFm, hFs, hFi⟩ := hF
  obtain ⟨G, hGm, hGs, hGi⟩ := hG
  refine ⟨F ∩ G, hFm.inter hGm, ?_, ?_⟩
  · rw [add_div, ENNReal.ofReal_add (by positivity) (by positivity), Set.compl_inter]
    exact (measure_union_le _ _).trans (add_le_add hFs hGs)
  · have h (x : Torus) :
        symmetricMaximal (f + g) x ≤ symmetricMaximal f x + symmetricMaximal g x := by
      unfold symmetricMaximal
      refine iSup_le fun n => ?_
      rw [symmetricPartialSum_add hf hg]
      refine (ENNReal.ofReal_le_ofReal
        (norm_add_le (symmetricPartialSum f n x) (symmetricPartialSum g n x))).trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add (le_iSup (fun N => ENNReal.ofReal ‖symmetricPartialSum f N x‖) n)
        (le_iSup (fun N => ENNReal.ofReal ‖symmetricPartialSum g N x‖) n)
    refine (lintegral_mono h).trans ?_
    rw [lintegral_add_left (measurable_symmetricMaximal _), add_mul,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add ((lintegral_mono_set inter_subset_left).trans hFi)
      ((lintegral_mono_set inter_subset_right).trans hGi)

/--
@isnad1 id=hasmaxco.2h4v.s5.4456e7e8a9dc from=translated src=- shape=223a328c vocab=f5e4c16e
-/
lemma HasMaxCost.rot {f j C} (h : HasMaxCost f j C)
    (c : ℂ) (hc : ‖c‖ = 1) : HasMaxCost (fun x => c * f x) j C := by
  simpa [HasMaxCost, symmetricMaximal_mul, hc] using h

end FourierLLogL

end OAI
