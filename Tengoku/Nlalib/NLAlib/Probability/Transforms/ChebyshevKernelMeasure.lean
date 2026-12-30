import Tengoku.Nlalib.NLAlib.Polynomial.FunctionApproximation.JacksonTensorApproximation
import Tengoku.Nlalib.NLAlib.Polynomial.FunctionApproximation.ChebyshevCube
import Tengoku.Nlalib.NLAlib.ForMathlib.Probability.KernelDensity
import Tengoku.Nlalib.NLAlib.ForMathlib.MeasureTheory.WassersteinOne

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-! # Actual probability laws from positive tensor Chebyshev kernels

The displayed finite Jackson kernel defines a Markov transition from the
closed Euclidean cube. Mixing against any input probability measure gives an
actual positive probability law, including for atomic input measures. Its
density is the finite polynomial determined by the mixed normalized moments.

Source: Musco--Musco--Shah--Urschel--West, arXiv:2605.31430v2, Theorem 2.5.
Atlas `tensor-chebyshev-kernel-measure`.
-/

noncomputable section
namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib 
open MeasureTheory ProbabilityTheory Polynomial.Chebyshev
open scoped ENNReal

namespace Tengoku.Nlalib.NLAlib

variable {ι : Type*} [Fintype ι]

/-- The actual positive tensor kernel as a Markov transition on coordinate
vectors; its output reference measure is the product Chebyshev measure.-/
def tensorChebyshevSmoothingKernel (M : ℕ) : Kernel (chebyshevCube ι) (ι → ℝ) :=
  (Kernel.const (chebyshevCube ι) (Measure.pi (fun _ : ι => measureT))).withDensity
    (fun r x => ENNReal.ofReal (tensorChebyshevJacksonKernel M x (WithLp.ofLp r.val)))

/-- The output law in the Euclidean transport space, constructed from the
actual Markov transition and input law.-/
def tensorChebyshevSmoothedLaw (μ : Measure (chebyshevCube ι)) (M : ℕ) :
    Measure (EuclideanSpace ℝ ι) :=
  ((tensorChebyshevSmoothingKernel M) ∘ₘ μ).map (WithLp.toLp 2)

/-- The actual averaged density against the coordinate product Chebyshev
measure. Its finite moment expansion is established separately.-/
def tensorChebyshevSmoothedDensity (μ : Measure (chebyshevCube ι)) (M : ℕ)
    (x : ι → ℝ) : ℝ :=
  ∫ r, tensorChebyshevJacksonKernel M x (WithLp.ofLp r.val) ∂μ

/-- The mixed normalized Chebyshev moments of the actual cube input law.-/
def tensorChebyshevMoment (μ : Measure (chebyshevCube ι)) (α : ι → ℕ) : ℝ :=
  ∫ r, tensorNormalizedChebyshev α (WithLp.ofLp r.val) ∂μ

/-- The density is precisely a finite polynomial in the coordinates, with
coefficients determined by the input law's finite mixed moments.
Source: Musco--Musco--Shah--Urschel--West, Theorem 2.5.
atlas: tensor-chebyshev-kernel-measure (partial)
@isnad1 id=eq.0h4v.s7.7272a2a98b97 from=translated src=- shape=5a0d8d70 vocab=bca09347
-/
theorem tensorChebyshevSmoothedDensity_eq_sum [DecidableEq ι]
    (μ : Measure (chebyshevCube ι)) [IsProbabilityMeasure μ] (M : ℕ) (x : ι → ℝ) :
    tensorChebyshevSmoothedDensity μ M x =
      ∑ α ∈ Fintype.piFinset (fun _ : ι => Finset.range (M + 1)),
        tensorChebyshevJacksonDamping M α * tensorNormalizedChebyshev α x *
          tensorChebyshevMoment μ α := by
  have : CompactSpace (chebyshevCube ι) := isCompact_iff_compactSpace.mp isCompact_chebyshevCube
  unfold tensorChebyshevSmoothedDensity
  simp_rw [tensorChebyshevJacksonKernel_eq_sum]
  rw [integral_finsetSum (f := fun (α : ι → ℕ) (r : chebyshevCube ι) =>
    tensorChebyshevJacksonDamping M α * tensorNormalizedChebyshev α x *
      tensorNormalizedChebyshev α (WithLp.ofLp r.val)) _ (fun α _ => ?_)]
  · simp_rw [integral_const_mul]
    rfl
  · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold tensorNormalizedChebyshev normalizedChebyshev
    fun_prop

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
