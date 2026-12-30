import Tengoku

namespace OAI

 

noncomputable section

open MeasureTheory Filter
open scoped BigOperators Topology

namespace FourierLLogL

abbrev Torus := AddCircle (2 * Real.pi)

instance circlePeriod_pos : Fact (0 < 2 * Real.pi) :=
  ⟨mul_pos (by norm_num) Real.pi_pos⟩

 
def circleMeasure : Measure Torus := AddCircle.haarAddCircle

 

def MemLLogL (f : Torus → ℂ) : Prop :=
  AEStronglyMeasurable f circleMeasure ∧
    Integrable (fun x ↦ ‖f x‖ * Real.log (2 + ‖f x‖)) circleMeasure

 

def symmetricPartialSum (f : Torus → ℂ) (N : ℕ) (x : Torus) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), AddCircle.fourierCoeff f k * AddCircle.fourier k x

 

 

instance : IsProbabilityMeasure circleMeasure := by
  unfold circleMeasure
  infer_instance

@[simp] theorem circleMeasure_univ : circleMeasure Set.univ = 1 :=
  measure_univ

 
theorem fourier_of_real (k : ℤ) (x : ℝ) :
    AddCircle.fourier k (x : Torus) = Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  rw [AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  field_simp

 

 

 
theorem MemLLogL.integrable {f : Torus → ℂ} (hf : MemLLogL f) :
    Integrable f circleMeasure := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (hf.2.div_const (Real.log 2)).mono' hf.1
  refine Filter.Eventually.of_forall fun x ↦ ?_
  apply (le_div_iff₀ hlog).2
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (by norm_num) (le_add_of_nonneg_right (norm_nonneg _)))
    (norm_nonneg _)

 

 

theorem continuous_symmetricPartialSum (f : Torus → ℂ) (N : ℕ) :
    Continuous (symmetricPartialSum f N) := by
  apply continuous_finsetSum
  intro k _
  exact continuous_const.mul (AddCircle.fourier k).continuous

theorem measurable_symmetricPartialSum (f : Torus → ℂ) (N : ℕ) :
    Measurable (symmetricPartialSum f N) :=
  (continuous_symmetricPartialSum f N).measurable

 

@[simp] theorem symmetricPartialSum_cutoff_zero (f : Torus → ℂ) (x : Torus) :
    symmetricPartialSum f 0 x = AddCircle.fourierCoeff f 0 := by
  simp [symmetricPartialSum]

theorem symmetricPartialSum_add {f g : Torus → ℂ}
    (hf : Integrable f circleMeasure) (hg : Integrable g circleMeasure)
    (N : ℕ) (x : Torus) :
    symmetricPartialSum (f + g) N x =
      symmetricPartialSum f N x + symmetricPartialSum g N x := by
  simp only [symmetricPartialSum, AddCircle.fourierCoeff_add hf hg, Pi.add_apply,
    add_mul, Finset.sum_add_distrib]

theorem symmetricPartialSum_const_mul (f : Torus → ℂ) (c : ℂ)
    (N : ℕ) (x : Torus) :
    symmetricPartialSum (fun y ↦ c * f y) N x = c * symmetricPartialSum f N x := by
  simp only [symmetricPartialSum, AddCircle.fourierCoeff_const_mul, Finset.mul_sum, mul_assoc]

 

 

 

 

 

 

 

 

 

 

 

 

 

 

 

 

 
def heightLayerSet (f : Torus → ℂ) (j : ℕ) : Set Torus :=
  {x | Real.exp ((2 : ℝ) ^ (j + 1)) ≤ ‖f x‖ ∧
    ‖f x‖ < Real.exp ((2 : ℝ) ^ (j + 2))}

 
def heightLayer (f : Torus → ℂ) (j : ℕ) : Torus → ℂ :=
  (heightLayerSet f j).indicator f

 
def heightLayerMass (f : Torus → ℂ) (j : ℕ) : ℝ :=
  ∫ x in heightLayerSet f j, ‖f x‖ ∂circleMeasure

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 1600000 in
theorem heightLayerSet_nullMeasurable {f : Torus → ℂ} (hf : MemLLogL f) (j : ℕ) :
    NullMeasurableSet (heightLayerSet f j) circleMeasure := by
  exact (nullMeasurableSet_le aemeasurable_const hf.1.norm.aemeasurable).inter
    (nullMeasurableSet_lt hf.1.norm.aemeasurable aemeasurable_const)

theorem MemLLogL.heightLayer_integrable {f : Torus → ℂ} (hf : MemLLogL f) (j : ℕ) :
    Integrable (heightLayer f j) circleMeasure :=
  hf.integrable.indicator₀ (heightLayerSet_nullMeasurable hf j)

theorem heightLayerMass_nonneg (f : Torus → ℂ) (j : ℕ) :
    0 ≤ heightLayerMass f j :=
  integral_nonneg (fun x ↦ norm_nonneg (f x))

theorem heightLayerMass_eq_integral_norm {f : Torus → ℂ} (hf : MemLLogL f) (j : ℕ) :
    heightLayerMass f j = ∫ x, ‖heightLayer f j x‖ ∂circleMeasure := by
  rw [heightLayerMass, ← integral_indicator₀ (heightLayerSet_nullMeasurable hf j)]
  simp only [heightLayer, norm_indicator_eq_indicator_norm]

 

 

 

 
def boundedPart (f : Torus → ℂ) : Torus → ℂ :=
  {x | ‖f x‖ < Real.exp 2}.indicator f

theorem MemLLogL.boundedPart_integrable {f : Torus → ℂ} (hf : MemLLogL f) :
    Integrable (boundedPart f) circleMeasure :=
  hf.integrable.indicator₀ (nullMeasurableSet_lt hf.1.norm.aemeasurable aemeasurable_const)

theorem norm_boundedPart_le (f : Torus → ℂ) (x : Torus) :
    ‖boundedPart f x‖ ≤ Real.exp 2 := by
  by_cases hx : ‖f x‖ < Real.exp 2
  · simpa [boundedPart, hx] using hx.le
  · simp [boundedPart, hx, Real.exp_nonneg]

theorem norm_heightLayer_le (f : Torus → ℂ) (j : ℕ) (x : Torus) :
    ‖heightLayer f j x‖ ≤ Real.exp ((2 : ℝ) ^ (j + 2)) := by
  by_cases hx : x ∈ heightLayerSet f j
  · simpa only [heightLayer, Set.indicator_of_mem hx] using hx.2.le
  · simp only [heightLayer, Set.indicator_of_notMem hx, norm_zero]
    exact Real.exp_nonneg _

 

 

 

end FourierLLogL

end

end OAI
