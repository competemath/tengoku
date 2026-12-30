import Tengoku.Nlalib.NLAlib.ForMathlib.Analysis.FourierCircle
import Tengoku.Seed.MeasureTheory.Measure.Haar.Unique

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Fourier convolution identities on the circle of period two pi

Haar invariance gives the exact character-convolution formula, and normalized Haar
integration agrees with the normalized full-period interval integral.

Upstreaming note: `integral_haarAddCircle_eq_inv_mul_intervalIntegral` is a short corollary of
Mathlib's `AddCircle.integral_haarAddCircle` and `AddCircle.intervalIntegral_preimage`, and
`fourier_apply_sub` of `fourier_apply_add` and `fourier_apply`; convenience forms that are
candidates for upstreaming next to those lemmas.
-/

noncomputable section
namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib 
open Complex MeasureTheory
open scoped Real ComplexConjugate

namespace Tengoku.Nlalib.NLAlib

open scoped Tengoku.Nlalib.NLAlib.TwoPi

/-- Subtracting circle arguments reverses the Fourier frequency in the second argument.
Source: Mathlib additive-circle Fourier characters; used by sharp `jackson-lipschitz`.
@isnad1 id=eq.0h3v.s9.b94dca091bff from=translated src=- shape=c84610b7 vocab=9e0e7eb6
-/
theorem fourier_apply_sub (k : ℤ) (x y : AddCircle (2 * Real.pi)) :
    AddCircle.fourier k (x - y) = AddCircle.fourier k x * AddCircle.fourier (-k) y := by
  rw [sub_eq_add_neg, fourier_apply_add]
  simp only [AddCircle.fourier_apply, smul_neg, neg_smul]

/-- Normalized Haar integration is the normalized full-period real interval integral.
Source: Mathlib's additive-circle Haar normalization; used by sharp `jackson-lipschitz`.
@isnad1 id=eq.0h1v.s7.0f60d22d9ed3 from=translated src=- shape=74b8d4d6 vocab=51bad321
-/
theorem integral_haarAddCircle_eq_inv_mul_intervalIntegral
    (f : AddCircle (2 * Real.pi) → ℝ) :
    (∫ t : AddCircle (2 * Real.pi), f t ∂AddCircle.haarAddCircle) =
      (2 * Real.pi)⁻¹ * ∫ t : ℝ in 0..2 * Real.pi, f (t : AddCircle (2 * Real.pi)) := by
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 f]
  simp only [zero_add, smul_eq_mul]

/-- Fourier coefficients of an even real-valued circle function are real. Haar reflection
and complex conjugation give this without an assumed coefficient-reality certificate.
Source: elementary Fourier symmetry; used by sharp `jackson-lipschitz`.
@isnad1 id=eq.1h2v.s8.14dbeb151c8a from=translated src=- shape=029a463a vocab=79d3de2f
-/
theorem im_fourierCoeff_of_even_real (g : AddCircle (2 * Real.pi) → ℝ)
    (heven : ∀ t, g (-t) = g t) (k : ℤ) :
    (AddCircle.fourierCoeff (fun t => (g t : ℂ)) k).im = 0 := by
  let f : AddCircle (2 * Real.pi) → ℂ := fun t => AddCircle.fourier (-k) t * (g t : ℂ)
  have h := MeasureTheory.integral_neg_eq_self f AddCircle.haarAddCircle
  have hterm : ∀ t : AddCircle (2 * Real.pi), f (-t) = conj (f t) := by
    intro t
    have hchar : AddCircle.fourier (-k) (-t) = AddCircle.fourier k t := by
      have hsub := fourier_apply_sub (-k) 0 t
      simpa only [zero_sub, neg_neg, AddCircle.fourier_eval_zero, one_mul] using hsub
    change AddCircle.fourier (-k) (-t) * (g (-t) : ℂ) = conj (AddCircle.fourier (-k) t * (g t : ℂ))
    rw [hchar, heven, map_mul, Complex.conj_ofReal, ← AddCircle.fourier_neg, neg_neg]
  simp_rw [hterm] at h
  rw [integral_conj] at h
  change conj (AddCircle.fourierCoeff (fun t => (g t : ℂ)) k) = AddCircle.fourierCoeff (fun t => (g t : ℂ)) k at h
  exact Complex.conj_eq_iff_im.mp h

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
