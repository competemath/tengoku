import Tengoku.Nlalib.NLAlib.Probability.Gaussian.Basic.StandardGaussian
import Tengoku.Seed.MeasureTheory.Constructions.BorelSpace.Complex
import Tengoku.Seed.MeasureTheory.Constructions.Pi

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Circular complex Gaussian product laws

The convention is `xi + I*eta`, with independent real `xi, eta ~ N(0,1)`.
Thus both real coordinates have variance one, and the complex second absolute
moment is two. No normalization by `sqrt 2` is included.
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
namespace Tengoku.Nlalib.NLAlib

/-- A circular complex Gaussian with independent standard real and imaginary
parts: `xi + I*eta`, rather than the variance-one complex normalization.-/
def circularComplexGaussian : Measure ℂ :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ))

private theorem measurable_mk : Measurable (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous.measurable

/-- The real and imaginary parts have the exact joint law of two independent
real `N(0,1)` variables, fixing the normalization of this complex Gaussian.
@isnad1 id=haslaw.0h0v.s5.db9b1e8f6f7d from=translated src=- shape=3d50068f vocab=7559a039
-/
theorem hasLaw_re_im_circularComplexGaussian :
    HasLaw (fun z : ℂ => (z.re, z.im))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) circularComplexGaussian := by
  refine ⟨(by fun_prop : Measurable (fun z : ℂ => (z.re, z.im))).aemeasurable, ?_⟩
  rw [circularComplexGaussian, Measure.map_map (by fun_prop) measurable_mk]
  exact Measure.map_id

/-- The finite product of independent circular complex Gaussians, each with
independent real and imaginary `N(0,1)` coordinates.-/
abbrev circularComplexGaussianVector (n : Type*) [Fintype n] : Measure (n → ℂ) :=
  Measure.pi fun _ => circularComplexGaussian

/-- Combine two real coordinate copies into their actual complex vector.-/
def complexifyVector {n : Type*} (x : n ⊕ n → ℝ) : n → ℂ :=
  fun i => ⟨x (.inl i), x (.inr i)⟩

/-- Combining real and imaginary coordinate copies is measurable.
@isnad1 id=measurab.0h1v.s5.32324fc3535b from=translated src=- shape=1fb18259 vocab=374084c4
-/
@[fun_prop] theorem measurable_complexifyVector {n : Type*} :
    Measurable (complexifyVector : (n ⊕ n → ℝ) → n → ℂ) := by
  apply Measurable.of_eval
  intro i
  have hp : Measurable (fun x : n ⊕ n → ℝ => (x (.inl i), x (.inr i))) :=
    (measurable_pi_apply (Sum.inl i)).prodMk (measurable_pi_apply (Sum.inr i))
  exact measurable_mk.comp hp

/-- Extract every real and imaginary coordinate into two disjoint index copies.-/
def realifyVector {n : Type*} (z : n → ℂ) : n ⊕ n → ℝ :=
  Sum.elim (fun i => (z i).re) (fun i => (z i).im)

/-- Real and imaginary coordinate extraction is measurable.
@isnad1 id=measurab.0h1v.s5.3e55d13884b9 from=translated src=- shape=13e7e49e vocab=4283c616
-/
@[fun_prop] theorem measurable_realifyVector {n : Type*} :
    Measurable (realifyVector : (n → ℂ) → n ⊕ n → ℝ) := by
  apply Measurable.of_eval
  intro i
  cases i <;> dsimp only [realifyVector, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
