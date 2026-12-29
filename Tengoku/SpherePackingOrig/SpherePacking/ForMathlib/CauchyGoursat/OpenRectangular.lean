/-
Copyright (c) 2025 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan
-/
module

public import Tengoku

/-! # Deforming Paths of Integration for Open Contours

In this file, we prove that if a function tends to zero as the imaginary part of its input tends to
infinity and satisfies Cauchy-Goursat-type conditions, then we can deform paths of integration along
rectangular contours that extend infinitely in the vertical direction.

TODO: Use `atImInfty` for vanishing as imaginary part tends to i infinity!
-/

@[expose] public section namespace Tengoku.SpherePackingOrig end Tengoku.SpherePackingOrig open Tengoku.SpherePackingOrig
open Set Real Complex intervalIntegral Metric Filter MeasureTheory

open scoped Interval Topology

namespace Complex

section aux

-- WHY ARE THESE NOT JUST `exact?`????!!!!
/--
@isnad1 id=eq.0h2v.s4.13ee02b030a3 from=translated src=- shape=81313614 vocab=79e43fea
-/
theorem re_of_real_add_real_mul_I (x y : ℝ) : (x + y * I).re = x := by simp
/--
@isnad1 id=eq.0h2v.s4.7adda54dc3ff from=translated src=- shape=e23c1e51 vocab=6c9c1533
-/
theorem im_of_real_add_real_mul_I (x y : ℝ) : (x + y * I).im = y := by simp

end aux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {x₁ x₂ : ℝ} (y : ℝ)

section Tendsto_Zero

end Tendsto_Zero

section Eventually_Eq_Zero

private lemma hzero (hcont : ContinuousOn f ([[x₁, x₂]] ×ℂ (Ici y))) (s : Set ℂ) (hs : s.Countable)
    (hdiff : ∀ x ∈ ((Ioo (min x₁ x₂) (max x₁ x₂)) ×ℂ (Ioi y)) \ s, DifferentiableAt ℂ f x) :
    ∀ m ≥ y, (∫ (x : ℝ) in x₁..x₂, f (x + y * I)) - (∫ (x : ℝ) in x₁..x₂, f (x + m * I))
      + (I • ∫ (t : ℝ) in y..m, f (x₂ + t * I)) - (I • ∫ (t : ℝ) in y..m, f (x₁ + t * I))
    = 0 := by
  intro m hm
  calc _
  _ = (((∫ (t : ℝ) in (x₁ + y * I).re..(x₂ + m * I).re, f (t + (x₁ + y * I).im * I))
      - ∫ (t : ℝ) in (x₁ + y * I).re..(x₂ + m * I).re, f (t + (x₂ + m * I).im * I))
      + I • ∫ (t : ℝ) in (x₁ + y * I).im..(x₂ + m * I).im, f ((x₂ + m * I).re + t * I))
      - I • ∫ (t : ℝ) in (x₁ + y * I).im..(x₂ + m * I).im, f ((x₁ + y * I).re + t * I) := by
      simp only [re_of_real_add_real_mul_I x₁ y, re_of_real_add_real_mul_I x₂ m,
                 im_of_real_add_real_mul_I x₁ y, im_of_real_add_real_mul_I x₂ m]
  _ = 0 := by
      refine Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
        f (x₁ + y * I) (x₂ + m * I) s hs ?_ ?_ <;>
      simp only [re_of_real_add_real_mul_I x₁ y, re_of_real_add_real_mul_I x₂ m,
                im_of_real_add_real_mul_I x₁ y, im_of_real_add_real_mul_I x₂ m]
      · apply hcont.mono
        rw [reProdIm_subset_iff]
        gcongr
        rw [uIcc_of_le hm]
        exact Icc_subset_Ici_self
      · intro z hz
        apply hdiff z
        obtain ⟨hz₁, hz₂⟩ := hz
        refine ⟨?_, hz₂⟩
        rw [mem_reProdIm] at hz₁ ⊢
        refine ⟨hz₁.1, ?_⟩
        rw [mem_Ioi]
        rw [inf_eq_left.2 hm] at hz₁
        exact hz₁.2.1

/-- A direct consequence of the **Cauchy-Goursat Theorem for rectangles**: given the conditions of
the Cauchy-Goursat Theorem between two vertical lines in the Complex plane, fixing some `y`, the
integral around rectangles bounded by these vertical lines, the horizontal line with imaginary
part `y`, and a horizontal line with imaginary part `m` is eventually equal to `0`.

By Cauchy-Goursat, it is immediate that this is true when `m ≥ y`. Indeed, the contents of this
lemma are not particularly nontrivial. The point is to state this fact using `eventually` result so
it will be compatible with `tendsto_congr'`, which is useful for applications.
@isnad1 id=eventual.3h6v.s9.8d7f1fb31272 from=translated src=- shape=37369776 vocab=03be52ad
-/
lemma integral_boundary_rect_eq_zero_eventually_atTop_of_differentiable_on_off_countable
    (hcont : ContinuousOn f ([[x₁, x₂]] ×ℂ (Ici y))) (s : Set ℂ) (hs : s.Countable)
    (hdiff : ∀ x ∈ ((Ioo (min x₁ x₂) (max x₁ x₂)) ×ℂ (Ioi y)) \ s, DifferentiableAt ℂ f x) :
    (fun (m : ℝ) ↦
      (∫ (x : ℝ) in x₁..x₂, f (x + y * I))
        - (∫ (x : ℝ) in x₁..x₂, f (x + m * I))
        + (I • ∫ (t : ℝ) in y..m, f (x₂ + t * I))
        - (I • ∫ (t : ℝ) in y..m, f (x₁ + t * I)))
    =ᶠ[atTop] (fun (_ : ℝ) ↦ 0) := by
  filter_upwards [eventually_ge_atTop y] with m hm
  exact hzero y hcont s hs hdiff m hm

end Eventually_Eq_Zero

section Contour_Deformation_Tensdsto

end Contour_Deformation_Tensdsto

section Contour_Deformation_of_Integrable_along_BOTH

end Contour_Deformation_of_Integrable_along_BOTH

----------------------------------------------------------------------------------------------------

section Contour_Deformation_of_Integrable_along_ONE

/- I'm not sure if the following is true. Certainly, from `hint₁`, it follows that the integral
of `f` along `x₂` does exist. But does that mean the integral of `‖f‖` along `x₂` also exists? -/

end Contour_Deformation_of_Integrable_along_ONE
end Complex
-- Tengoku: root names of this library moved to Tengoku.SpherePackingOrig so they do not collide with other libraries (generated)
