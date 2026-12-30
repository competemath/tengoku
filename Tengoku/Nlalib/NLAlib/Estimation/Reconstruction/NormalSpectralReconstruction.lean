import Tengoku.Nlalib.NLAlib.Estimation.Reconstruction.NormalMixedQuery
import Tengoku.Nlalib.NLAlib.Probability.Transforms.ChebyshevCubeSmoothing

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Positive normal spectral reconstruction from the observed moment table

The output density uses only the finite cross-Gram array. For native moments it
is exactly the actual positive Jackson-kernel mixture, so positivity and mass
one are consequences of the input model, rather than assumptions on an array.
Source: MMSUW 2026, Algorithms 1--2 and Theorem 2.5.
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Matrix
namespace Tengoku.Nlalib.NLAlib
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Read a retained tensor mode from the observed complex cross-Gram table.-/
def normalMomentTable (M : ℕ) (Γ : Matrix (Fin (M+1)) (Fin (M+1)) ℂ)
    (α : Fin 2 → ℕ) : ℝ :=
  if h : ∀ i, α i < M+1 then (Γ ⟨α 0,h 0⟩ ⟨α 1,h 1⟩).re else 0

/-- The explicit finite density computed from the observed array.-/
def normalMomentDensity (M : ℕ) (Γ : Matrix (Fin (M+1)) (Fin (M+1)) ℂ)
    (x : Fin 2 → ℝ) : ℝ :=
  ∑ α ∈ Fintype.piFinset (fun _ : Fin 2 => Finset.range (M+1)),
    tensorChebyshevJacksonDamping M α * tensorNormalizedChebyshev α x * normalMomentTable M Γ α

/-- Interpret the finite density in the complex plane through the isometric
real/imaginary coordinates. The definition uses no matrix or spectral data.-/
def normalMomentDensityLaw (M : ℕ) (Γ : Matrix (Fin (M+1)) (Fin (M+1)) ℂ) : Measure ℂ :=
  (((Measure.pi (fun _ : Fin 2 => Polynomial.Chebyshev.measureT)).withDensity
    (fun x => ENNReal.ofReal (normalMomentDensity M Γ x))).map (WithLp.toLp 2)).map
      Complex.orthonormalBasisOneI.repr.symm

/-- An oracle-independent strategy: two vector recurrences followed by the
explicit positive finite density reconstruction.-/
def normalSpectralDensityProgram (b : n → ℂ) (M : ℕ) :
    QueryProgram (Bool × (n → ℂ)) (n → ℂ) (Measure ℂ)
      (hermitianPartChebyshevCost M+hermitianPartChebyshevCost M) :=
  (normalMixedMomentProgram b M).map (normalMomentDensityLaw M)

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
