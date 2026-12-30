import Tengoku.Nlalib.NLAlib.Polynomial.FunctionApproximation.GaussChebyshevQuadrature
import Tengoku.Nlalib.NLAlib.Probability.Transforms.ChebyshevKernelMeasure
import Tengoku.Nlalib.NLAlib.Probability.Transforms.TensorChebyshevMomentWasserstein

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Positive tensor Gauss-Chebyshev discretization

Sample the actual positive Jackson density on the `(M+1)`-point root grid in
each coordinate. Exact product quadrature retains all first `M` tensor moments.
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
open Real MeasureTheory Finset Set Polynomial.Chebyshev
open scoped NNReal ENNReal
namespace Tengoku.Nlalib.NLAlib
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual root-grid point in Euclidean coordinate space.-/
def tensorGaussChebyshevNode (L : ℕ) (σ : ι → Fin L) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => chebyshevZero L (σ i))

/-- Equal tensor-product Gauss weights applied to an actual scalar function.-/
def tensorGaussChebyshevRule (L : ℕ) (f : (ι → ℝ) → ℝ) : ℝ :=
  (π/L)^Fintype.card ι * ∑ σ : ι → Fin L,f (WithLp.ofLp (tensorGaussChebyshevNode L σ))

omit [DecidableEq ι] in
/-- Every tensor root-grid point belongs to the exact approximation cube.
@isnad1 id=mem.0h3v.s4.ac8561263ab5 from=translated src=- shape=e16f25d4 vocab=0799c172
-/
theorem tensorGaussChebyshevNode_mem (L : ℕ) (σ : ι → Fin L) :
    tensorGaussChebyshevNode L σ ∈ chebyshevCube ι :=
  fun i => chebyshevZero_mem_Icc L (σ i)

private theorem tensorGaussChebyshevRule_prod (L : ℕ) (f : ι → ℝ → ℝ) :
    tensorGaussChebyshevRule L (fun x => ∏ i,f i (x i)) =
      ∏ i,gaussChebyshevRule L (f i) := by
  simp only [gaussChebyshevRule,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  rw [Fintype.prod_sum]
  rfl

private theorem tensorGaussChebyshevRule_sum {κ : Type*} (s : Finset κ)
    (f : κ → (ι → ℝ) → ℝ) (L : ℕ) :
    tensorGaussChebyshevRule L (fun x => ∑ a ∈ s,f a x) =
      ∑ a ∈ s,tensorGaussChebyshevRule L (f a) := by
  unfold tensorGaussChebyshevRule
  rw [Finset.sum_comm,Finset.mul_sum]

private theorem tensorGaussChebyshevRule_const_mul (L : ℕ) (c : ℝ) (f : (ι → ℝ) → ℝ) :
    tensorGaussChebyshevRule L (fun x => c*f x) = c*tensorGaussChebyshevRule L f := by
  unfold tensorGaussChebyshevRule
  rw [← Finset.mul_sum]
  ring

omit [DecidableEq ι] in
private theorem integral_tensorNormalizedChebyshev_mul (α β : ι → ℕ) :
    (∫ x,tensorNormalizedChebyshev α x*tensorNormalizedChebyshev β x
      ∂Measure.pi (fun _ : ι => measureT)) = if α=β then 1 else 0 := by
  simp only [tensorNormalizedChebyshev,← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i x => normalizedChebyshev (α i) x*normalizedChebyshev (β i) x)]
  simp only [integral_normalizedChebyshev_mul]
  by_cases he : α=β
  · subst β;simp
  · rw [ite_eq_right he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Discrete tensor orthonormality is inherited from the proven scalar rule.
@isnad1 id=eq.3h4v.s6.66d050fa98fc from=translated src=- shape=fc691810 vocab=14082e7a
-/
theorem tensorGaussChebyshevRule_normalized_mul {L : ℕ} (hL : 0<L)
    (α β : ι → ℕ) (hα : ∀ i,α i<L) (hβ : ∀ i,β i<L) :
    tensorGaussChebyshevRule L (fun x => tensorNormalizedChebyshev α x*tensorNormalizedChebyshev β x) =
      if α=β then 1 else 0 := by
  simp only [tensorNormalizedChebyshev,← Finset.prod_mul_distrib]
  rw [tensorGaussChebyshevRule_prod L (fun i x => normalizedChebyshev (α i) x*normalizedChebyshev (β i) x)]
  simp_rw [gaussChebyshevRule_normalized_mul hL (hα _) (hβ _)]
  by_cases he : α=β
  · subst β;simp
  · rw [ite_eq_right he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

omit [DecidableEq ι] in
/-- The averaged Jackson density is nonnegative at every point in the cube.
@isnad1 id=le.1h4v.s6.eaecb6766ce6 from=translated src=- shape=fc8296c0 vocab=f9b3b276
-/
theorem tensorChebyshevSmoothedDensity_nonneg
    (μ : Measure (chebyshevCube ι)) (M : ℕ) {x : ι → ℝ}
    (hx : ∀ i,x i ∈ Icc (-1 : ℝ) 1) :
    0 ≤ tensorChebyshevSmoothedDensity μ M x := by
  apply integral_nonneg
  intro r
  exact tensorChebyshevJacksonKernel_nonneg M hx r.property

/-- Exact quadrature of density times every retained normalized tensor mode.
@isnad1 id=eq.1h4v.s7.44ccbc5514d4 from=translated src=- shape=76bd038a vocab=a4511afb
-/
theorem tensorGaussChebyshevRule_density_mul_eq_integral
    (μ : Measure (chebyshevCube ι)) [IsProbabilityMeasure μ] (M : ℕ)
    (β : ι → ℕ) (hβ : ∀ i,β i≤M) :
    tensorGaussChebyshevRule (M+1) (fun x =>
      tensorChebyshevSmoothedDensity μ M x*tensorNormalizedChebyshev β x) =
      ∫ x,tensorChebyshevSmoothedDensity μ M x*tensorNormalizedChebyshev β x
        ∂Measure.pi (fun _ : ι => measureT) := by
  simp_rw [tensorChebyshevSmoothedDensity_eq_sum,Finset.sum_mul]
  rw [tensorGaussChebyshevRule_sum,integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro α hα
    have hα' i : α i<M+1 := mem_range.mp (Fintype.mem_piFinset.mp hα i)
    have hβ' i : β i<M+1 := Nat.lt_succ_of_le (hβ i)
    simp_rw [show ∀ x : ι → ℝ,tensorChebyshevJacksonDamping M α*tensorNormalizedChebyshev α x*
      tensorChebyshevMoment μ α*tensorNormalizedChebyshev β x =
      (tensorChebyshevJacksonDamping M α*tensorChebyshevMoment μ α)*
        (tensorNormalizedChebyshev α x*tensorNormalizedChebyshev β x) from fun x => by ring]
    rw [tensorGaussChebyshevRule_const_mul,integral_const_mul,
      tensorGaussChebyshevRule_normalized_mul (by omega) α β hα' hβ',
      integral_tensorNormalizedChebyshev_mul]
  · intro α _
    apply integrable_pi_measureT_of_continuous
    fun_prop

/-- The actual finite density is continuous, including outside the cube.
@isnad1 id=continuo.0h3v.s7.9ce5e32bb0eb from=translated src=- shape=419512bd vocab=d0f46016
-/
@[fun_prop] theorem continuous_tensorChebyshevSmoothedDensity
    (μ : Measure (chebyshevCube ι)) [IsProbabilityMeasure μ] (M : ℕ) :
    Continuous (tensorChebyshevSmoothedDensity μ M) := by
  have he : tensorChebyshevSmoothedDensity μ M = fun x =>
      ∑ α ∈ Fintype.piFinset (fun _ : ι => range (M+1)),
        tensorChebyshevJacksonDamping M α*tensorNormalizedChebyshev α x*tensorChebyshevMoment μ α :=
    funext (tensorChebyshevSmoothedDensity_eq_sum μ M)
  rw [he]
  fun_prop

/-- The actual nonnegative quadrature weight at one tensor root-grid point.-/
def tensorChebyshevQuadratureWeight (μ : Measure (chebyshevCube ι)) (M : ℕ)
    (σ : ι → Fin (M+1)) : ℝ≥0 :=
  (((π/(M+1))^Fintype.card ι)*tensorChebyshevSmoothedDensity μ M
    (WithLp.ofLp (tensorGaussChebyshevNode (M+1) σ))).toNNReal

omit [DecidableEq ι] in
/-- The nonnegative weight is the literal density sample times its Gauss weight.
@isnad1 id=eq.0h4v.s7.700dcedfd105 from=translated src=- shape=6749a54a vocab=ab0a9aa6
-/
theorem coe_tensorChebyshevQuadratureWeight (μ : Measure (chebyshevCube ι)) (M : ℕ)
    (σ : ι → Fin (M+1)) :
    (tensorChebyshevQuadratureWeight μ M σ : ℝ) =
      (π/(M+1))^Fintype.card ι * tensorChebyshevSmoothedDensity μ M
        (WithLp.ofLp (tensorGaussChebyshevNode (M+1) σ)) := by
  apply Real.coe_toNNReal _
  exact mul_nonneg (by positivity)
    (tensorChebyshevSmoothedDensity_nonneg μ M (tensorGaussChebyshevNode_mem (M+1) σ))

/-- The sampled positive Jackson density, as an actual finite Euclidean law.-/
def tensorChebyshevQuadratureLaw (μ : Measure (chebyshevCube ι)) (M : ℕ) :
    Measure (EuclideanSpace ℝ ι) :=
  ∑ σ : ι → Fin (M+1),tensorChebyshevQuadratureWeight μ M σ •
    Measure.dirac (tensorGaussChebyshevNode (M+1) σ)

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
