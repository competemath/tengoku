import Tengoku.Degiorgi.DeGiorgi.SobolevSpace.WeakDerivatives

/-!
# Chapter 02: Sobolev Witness Layer

This module introduces `W^{1,p}` membership predicates, explicit witnesses, and
zero-trace witness operations.
-/

noncomputable section

open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `MemW1p p f Ω μ` means `f ∈ W^{1,p}(Ω)` with respect to `μ`.-/
def MemW1p (p : ℝ≥0∞) (f : E → ℝ) (Ω : Set E)
    (μ : Measure E := volume) : Prop :=
  MemLp f p (μ.restrict Ω) ∧
  ∀ i : Fin d, ∃ g : E → ℝ,
    MemLp g p (μ.restrict Ω) ∧ HasWeakPartialDeriv i g f Ω

/-- An explicit `W^{1,p}` witness carrying the weak gradient.-/
structure MemW1pWitness (p : ℝ≥0∞) (f : E → ℝ) (Ω : Set E)
    (μ : Measure E := volume) where
  /-- The function itself lies in `L^p(Ω)`.-/
  memLp : MemLp f p (μ.restrict Ω)
  /-- The weak gradient field.-/
  weakGrad : E → E
  /-- Each weak-gradient component lies in `L^p(Ω)`.-/
  weakGrad_component_memLp : ∀ i : Fin d,
    MemLp (fun x => weakGrad x i) p (μ.restrict Ω)
  /-- The displayed gradient is indeed a weak gradient.-/
  isWeakGrad : HasWeakGrad weakGrad f Ω

/-- `H¹(Ω) = W^{1,2}(Ω)`.-/
abbrev MemH1 (f : E → ℝ) (Ω : Set E) (μ : Measure E := volume) :=
  MemW1p 2 f Ω μ

/-- `W₀^{1,p}(Ω)` defined via approximation by smooth compactly supported
functions with convergence in both the function and gradient `L^p` norms.-/
def MemW01p (p : ℝ≥0∞) (f : E → ℝ) (Ω : Set E)
    (μ : Measure E := volume) : Prop :=
  MemW1p p f Ω μ ∧
  ∃ (hw : MemW1pWitness p f Ω μ) (φ : ℕ → E → ℝ),
    (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
    (∀ n, HasCompactSupport (φ n)) ∧
    (∀ n, tsupport (φ n) ⊆ Ω) ∧
    Tendsto (fun n => eLpNorm (fun x => φ n x - f x) p (μ.restrict Ω))
      atTop (nhds 0) ∧
    ∀ i : Fin d,
      Tendsto (fun n => eLpNorm
        (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
        p (μ.restrict Ω))
        atTop (nhds 0)

/-- `H₀¹(Ω) = W₀^{1,2}(Ω)`.-/
abbrev MemH01 (f : E → ℝ) (Ω : Set E) (μ : Measure E := volume) :=
  MemW01p 2 f Ω μ

/-- Choose an explicit weak-gradient witness from `W^{1,p}` membership.-/
noncomputable def MemW1p.someWitness
    {p : ℝ≥0∞} {Ω : Set E} {f : E → ℝ} {μ : Measure E}
    (hf : MemW1p p f Ω μ) :
    MemW1pWitness p f Ω μ := by
  rcases hf with ⟨hf_memLp, hf_grad⟩
  choose g hg_memLp hg_weak using hf_grad
  let G : E → E := fun x => WithLp.toLp 2 fun i => g i x
  exact
    { memLp := hf_memLp
      weakGrad := G
      weakGrad_component_memLp := hg_memLp
      isWeakGrad := hg_weak }

noncomputable def MemW1pWitness.restrict
    {p : ℝ≥0∞} {Ω Ω' : Set E} {f : E → ℝ}
    (hΩ' : IsOpen Ω')
    (hsub : Ω' ⊆ Ω)
    (hw : MemW1pWitness p f Ω) :
    MemW1pWitness p f Ω' where
  memLp := hw.memLp.mono_measure (Measure.restrict_mono_set volume hsub)
  weakGrad := hw.weakGrad
  weakGrad_component_memLp := by
    intro i
    exact (hw.weakGrad_component_memLp i).mono_measure (Measure.restrict_mono_set volume hsub)
  isWeakGrad := by
    intro i
    exact HasWeakPartialDeriv.restrict hΩ' hsub (hw.isWeakGrad i)

/-- Multiply a `W^{1,2}` witness by a scalar.-/
noncomputable def MemW1pWitness.smul
    {Ω : Set E} {u : E → ℝ}
    (hu : MemW1pWitness 2 u Ω) (c : ℝ) :
    MemW1pWitness 2 (fun x => c * u x) Ω where
  memLp := hu.memLp.const_mul c
  weakGrad := fun x => c • hu.weakGrad x
  weakGrad_component_memLp := by
    intro i
    simpa [Pi.smul_apply, smul_eq_mul] using (hu.weakGrad_component_memLp i).const_mul c
  isWeakGrad := by
    intro i φ hφ hφ_supp hφ_sub
    let ei : E := EuclideanSpace.single i (1 : ℝ)
    have hu_eq := hu.isWeakGrad i φ hφ hφ_supp hφ_sub
    have hderiv_cont : Continuous (fun x => (fderiv ℝ φ x) ei) :=
      (hφ.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
        continuous_const
    have hderiv_supp : HasCompactSupport (fun x => (fderiv ℝ φ x) ei) :=
      hφ_supp.fderiv_apply (𝕜 := ℝ) ei
    have hu_int : Integrable (fun x => u x * (fderiv ℝ φ x) ei) (volume.restrict Ω) := by
      have hu_loc : LocallyIntegrable u (volume.restrict Ω) :=
        hu.memLp.locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hu_loc.integrable_smul_right_of_hasCompactSupport hderiv_cont hderiv_supp
    have hgu_int : Integrable (fun x => hu.weakGrad x i * φ x) (volume.restrict Ω) := by
      have hgu_loc : LocallyIntegrable (fun x => hu.weakGrad x i) (volume.restrict Ω) :=
        (hu.weakGrad_component_memLp i).locallyIntegrable (by norm_num)
      simpa [smul_eq_mul] using
        hgu_loc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφ_supp
    calc
      ∫ x in Ω, (c * u x) * (fderiv ℝ φ x) ei
          = ∫ x in Ω, c * (u x * (fderiv ℝ φ x) ei) := by
              congr with x
              ring
      _ = c * ∫ x in Ω, u x * (fderiv ℝ φ x) ei := by
            rw [integral_const_mul]
      _ = c * (-∫ x in Ω, hu.weakGrad x i * φ x) := by rw [hu_eq]
      _ = -(c * ∫ x in Ω, hu.weakGrad x i * φ x) := by ring
      _ = -∫ x in Ω, c * (hu.weakGrad x i * φ x) := by
            rw [integral_const_mul]
      _ = -∫ x in Ω, (c * hu.weakGrad x i) * φ x := by
            congr 2
            ext x
            ring
      _ = -∫ x in Ω, ((fun x => c • hu.weakGrad x) x i * φ x) := by
            simp [smul_eq_mul]

/-- A smooth compactly supported function on `ℝ^d` carries a canonical
`W^{1,p}` witness on the whole space.-/
noncomputable def MemW1pWitness.of_contDiff_hasCompactSupport
    {p : ℝ≥0∞} {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hf_supp : HasCompactSupport f) :
    MemW1pWitness p f Set.univ where
  memLp := hf.continuous.memLp_of_hasCompactSupport hf_supp
  weakGrad := fun x =>
    WithLp.toLp 2 fun i => (fderiv ℝ f x) (EuclideanSpace.single i 1)
  weakGrad_component_memLp := by
    intro i
    have hderiv_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) :=
      (hf.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const
    exact hderiv_smooth.continuous.memLp_of_hasCompactSupport (hf_supp.fderiv_apply (𝕜 := ℝ) _)
  isWeakGrad := by
    intro i
    simpa [PiLp.toLp_apply] using
      (HasWeakPartialDeriv.of_contDiff (Ω := Set.univ) (i := i)
        (f := f) isOpen_univ (hf.of_le (by norm_cast)))

omit [NeZero d] in
/-- The weak gradient field of a witness lies in `L^p(Ω)` as a Euclidean-space
valued map.-/
theorem MemW1pWitness.weakGrad_memLp
    {p : ℝ≥0∞} {Ω : Set E} {f : E → ℝ} {μ : Measure E}
    (hw : MemW1pWitness p f Ω μ) :
    MemLp hw.weakGrad p (μ.restrict Ω) := by
  refine MemLp.of_eval_piLp ?_
  intro i
  simpa using hw.weakGrad_component_memLp i

omit [NeZero d] in
/-- Forget the zero-trace approximation data from a `W₀^{1,p}` witness.-/
theorem MemW01p.memW1p
    {p : ℝ≥0∞} {Ω : Set E} {f : E → ℝ} {μ : Measure E}
    (hf : MemW01p p f Ω μ) :
    MemW1p p f Ω μ :=
  hf.1

end DeGiorgi
