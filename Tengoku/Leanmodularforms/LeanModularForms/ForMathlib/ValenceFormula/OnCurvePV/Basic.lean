/-
Copyright (c) 2024. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.ValenceFormula.Boundary.Smooth
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.GeneralizedResidueTheory.PVInfrastructure.UniformStepBound
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.GeneralizedResidueTheory.OnCurvePV.Basic
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.ValenceFormula.WindingWeights.I
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.ValenceFormula.WindingWeights.Rho
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.ValenceFormula.WindingWeights.RhoPlusOne

/-!
# On-Curve PV: Infrastructure

Bridge lemmas, elliptic point CPV, segment geometry helpers, arc injectivity,
and CPV helper lemmas (avoidance, concatenation, sub-interval extension, integrability).
-/
namespace Tengoku.Leanmodularforms end Tengoku.Leanmodularforms open Tengoku.Leanmodularforms
open Complex MeasureTheory Set Filter Topology
open scoped Real Interval

attribute [local instance] Classical.propDecidable

noncomputable section

lemma _root_.Tengoku.Leanmodularforms.fdBoundary_H_seg1_re' (H : ℝ) {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (fdBoundary_H H t).re = 1/2 := by
  rw [fdBoundary_H_eq_seg1_H ht1]
  simp [fdBoundary_seg1_H, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im]

lemma _root_.Tengoku.Leanmodularforms.fdBoundary_H_seg4_re' (H : ℝ) {t : ℝ} (ht3 : 3 < t) (ht4 : t ≤ 4) :
    (fdBoundary_H H t).re = -1/2 := by
  rw [fdBoundary_H_eq_seg4_H ht3 ht4]
  simp [fdBoundary_seg4_H, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.div_ofNat]

lemma _root_.Tengoku.Leanmodularforms.fdBoundary_H_seg5_re' (H : ℝ) {t : ℝ} (ht4 : 4 < t) (_ht5 : t ≤ 5) :
    (fdBoundary_H H t).re = t - 9/2 := by
  rw [fdBoundary_H_eq_seg5_H ht4]
  simp [fdBoundary_seg5_H, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]

lemma _root_.Tengoku.Leanmodularforms.fdBoundary_H_seg5_im' (H : ℝ) {t : ℝ} (ht4 : 4 < t) (_ht5 : t ≤ 5) :
    (fdBoundary_H H t).im = H := by
  rw [fdBoundary_H_eq_seg5_H ht4]
  simp [fdBoundary_seg5_H, Complex.add_im, Complex.sub_im, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]

lemma _root_.Tengoku.Leanmodularforms.fdBoundary_H_arc_re' (H : ℝ) {t : ℝ} (ht1 : 1 < t) (ht3 : t < 3) :
    (fdBoundary_H H t).re = Real.cos (Real.pi * (1 + t) / 6) := by
  rw [fdBoundary_H_eq_arc ht1 ht3, Complex.exp_ofReal_mul_I_re]

lemma _root_.Tengoku.Leanmodularforms.fdBoundary_H_arc_im' (H : ℝ) {t : ℝ} (ht1 : 1 < t) (ht3 : t < 3) :
    (fdBoundary_H H t).im = Real.sin (Real.pi * (1 + t) / 6) := by
  rw [fdBoundary_H_eq_arc ht1 ht3, Complex.exp_ofReal_mul_I_im]

end
-- Tengoku: root names of this library moved to Tengoku.Leanmodularforms so they do not collide with other libraries (generated)
