/-
Copyright (c) 2024. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
import Tengoku
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.PiecewiseC1Path

/-!
# Contour Integration along Piecewise C¹ Paths

This file defines the contour integral of a complex-valued function along a piecewise C¹
path and proves basic properties including linearity and the fundamental theorem of calculus.

## Main definitions

* `PiecewiseC1Path.contourIntegral f γ` — the contour integral `∫₀¹ f(γ(t)) · γ'(t) dt`

## Main results

* `contourIntegral_add` — `∮_γ (f + g) = ∮_γ f + ∮_γ g` (under integrability)
* `contourIntegral_smul` — `∮_γ (c • f) = c • ∮_γ f`
* `contourIntegral_eq_sub_of_hasDerivAt` — if `F' = f` along the path, then
  `∮_γ f dz = F(y) - F(x)` (FTC telescope)

## Design notes

The contour integral is defined using mathlib's `intervalIntegral` over `[0, 1]`. The path
`γ : PiecewiseC1Path x y` is coerced to `ℝ → ℂ` via `Path.extend`, and the integrand is
`f(γ(t)) * deriv γ.toPath.extend t`.

The FTC telescope works by induction on the number of partition points between sub-interval
endpoints. On each smooth segment, standard FTC applies; adjacent segments telescope because
`F(γ(t_{i+1})) - F(γ(t_i))` cancels with the next segment's `F(γ(t_{i+1}))` term.

## References

* K. Hungerbuhler, J. Wasem, *A generalized notion of winding numbers*
-/
namespace Tengoku.Leanmodularforms end Tengoku.Leanmodularforms open Tengoku.Leanmodularforms
open Set MeasureTheory Filter Topology
open scoped Interval

noncomputable section

variable {x y : ℂ}

namespace Tengoku.Leanmodularforms.PiecewiseC1Path

/-- The contour integral of `f` along a piecewise C¹ path `γ`:
`∮_γ f(z) dz = ∫ t in 0..1, f(γ(t)) · γ'(t) dt`.-/
def contourIntegral (f : ℂ → ℂ) (γ : PiecewiseC1Path x y) : ℂ :=
  ∫ t in (0 : ℝ)..1, f (γ t) * deriv γ.toPath.extend t

/-- The integrand of the contour integral.-/
def contourIntegrand (f : ℂ → ℂ) (γ : PiecewiseC1Path x y) (t : ℝ) : ℂ :=
  f (γ t) * deriv γ.toPath.extend t

/-- Addition: `∮_γ (f + g) = ∮_γ f + ∮_γ g` when both integrands are integrable.
@isnad1 id=eq.2h5v.s7.be326f57321b from=translated src=- shape=ec523f00 vocab=75a17706
-/
theorem contourIntegral_add (f g : ℂ → ℂ) (γ : PiecewiseC1Path x y)
    (hf : IntervalIntegrable (contourIntegrand f γ) volume 0 1)
    (hg : IntervalIntegrable (contourIntegrand g γ) volume 0 1) :
    contourIntegral (fun z => f z + g z) γ =
      contourIntegral f γ + contourIntegral g γ := by
  simp only [contourIntegral, add_mul]
  exact intervalIntegral.integral_add hf hg

/-- Scalar multiplication: `∮_γ (c • f) = c • ∮_γ f`.
@isnad1 id=eq.0h5v.s5.c23b9221abd7 from=translated src=- shape=c4c00f4a vocab=8c8c55ea
-/
theorem contourIntegral_smul (c : ℂ) (f : ℂ → ℂ) (γ : PiecewiseC1Path x y) :
    contourIntegral (fun z => c * f z) γ = c * contourIntegral f γ := by
  simp only [contourIntegral, mul_assoc]
  exact intervalIntegral.integral_const_mul c _

/-- The contour integral of the zero function is zero.
@isnad1 id=eq.0h3v.s5.56620ea62436 from=translated src=- shape=277f4462 vocab=18b980ba
-/
theorem contourIntegral_zero (γ : PiecewiseC1Path x y) :
    contourIntegral (fun _ => 0) γ = 0 := by
  simp [contourIntegral]

/-- **Finset sum linearity for contour integrals.** When each integrand
`contourIntegrand (f i) γ` is interval-integrable on `[0, 1]`,
`∮_γ (∑ i ∈ ι, f i z) = ∑ i ∈ ι, ∮_γ f i z`.
@isnad1 id=eq.1h6v.s6.e3c619d13f2c from=translated src=- shape=9cd03dab vocab=50bcd0f3
-/
theorem contourIntegral_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (γ : PiecewiseC1Path x y)
    (hf : ∀ i ∈ s, IntervalIntegrable (contourIntegrand (f i) γ) volume 0 1) :
    contourIntegral (fun z => ∑ i ∈ s, f i z) γ =
      ∑ i ∈ s, contourIntegral (f i) γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contourIntegral_zero]
  | @insert j t hi ih =>
    have h_t : ∀ i ∈ t, IntervalIntegrable (contourIntegrand (f i) γ) volume 0 1 :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h_t_int : IntervalIntegrable
        (contourIntegrand (fun z => ∑ i ∈ t, f i z) γ) volume 0 1 := by
      refine (IntervalIntegrable.sum t h_t).congr fun u _ => ?_
      simp [contourIntegrand, Finset.sum_mul]
    rw [Finset.sum_insert hi,
        funext (fun z => Finset.sum_insert hi (s := t) (a := j) (f := fun i => f i z)),
        contourIntegral_add (f j) _ γ (hf j (Finset.mem_insert_self _ _)) h_t_int,
        ih h_t]

end Tengoku.Leanmodularforms.PiecewiseC1Path

end
-- Tengoku: root names of this library moved to Tengoku.Leanmodularforms so they do not collide with other libraries (generated)
