/-
Copyright (c) 2024. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.ValenceFormula.WindingWeights.Common
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.ContourIntegral.CrossingLimit

/-!
# Winding Number Weight at ρ

PV integral computation and generalized winding number of `fdBoundary_H`
around the elliptic point ρ = e^{2πi/3}.

## Main Results

* `pv_integral_at_rho_tendsto` — PV integral converges to -iπ/3
* `gWN_fdBoundary_H_at_rho` — gWN = -1/6 at ρ
-/
namespace Tengoku.Leanmodularforms end Tengoku.Leanmodularforms open Tengoku.Leanmodularforms
open Complex MeasureTheory Set Filter Topology
open scoped Real Interval

attribute [local instance] Classical.propDecidable

noncomputable section

/-- On seg 0: `γ(t) - ρ` has `re = 1`.
@isnad1 id=eq.1h2v.s5.6f9cce54dc03 from=translated src=- shape=ebb455ee vocab=62597c95
-/
theorem _root_.Tengoku.Leanmodularforms.fdBoundary_H_sub_rho_seg0_re (H : ℝ) {t : ℝ} (ht : t ≤ 1) :
    (fdBoundary_H H t - ellipticPointRho).re = 1 := by
  rw [fdBoundary_H_seg1 H ht]; simp [ellipticPointRho, ellipticPointRho']; ring

/-- On seg 0: `γ(t) - ρ ∈ slitPlane` since `re = 1 > 0`.
@isnad1 id=mem.1h2v.s5.7770999f9a40 from=translated src=- shape=a199ed25 vocab=c1c669b2
-/
theorem _root_.Tengoku.Leanmodularforms.fdBoundary_H_sub_rho_seg0_slitPlane (H : ℝ) {t : ℝ} (ht : t ≤ 1) :
    fdBoundary_H H t - ellipticPointRho ∈ slitPlane :=
  Complex.mem_slitPlane_iff.mpr <| Or.inl <| by
    rw [fdBoundary_H_sub_rho_seg0_re H ht]; norm_num

/-- Real part of the arc displacement `↑(cos θ) + ↑(sin θ)·I - ρ` is `cos θ + 1/2`.-/
private lemma re_arc_sub_rho (θ : ℝ) :
    (↑(Real.cos θ) + ↑(Real.sin θ) * I - (-1 / 2 + ↑(Real.sqrt 3) / 2 * I) : ℂ).re =
      Real.cos θ + 1 / 2 := by
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.neg_re, Complex.one_re,
    Complex.div_ofNat_re, Complex.div_ofNat_im, zero_div]; ring

/-- On seg 1: `γ(t) - ρ` has `re = cos(θ(t)) + 1/2` where `θ ∈ [π/3, π/2]`,
    so `cos(θ) ∈ [0, 1/2]` and `re ∈ [1/2, 1] > 0`.
@isnad1 id=lt.2h2v.s5.1f195e475723 from=translated src=- shape=ddd3a73c vocab=517a4127
-/
theorem _root_.Tengoku.Leanmodularforms.fdBoundary_H_sub_rho_seg1_re (H : ℝ) {t : ℝ} (ht1 : 1 < t) (ht2 : t ≤ 2) :
    (fdBoundary_H H t - ellipticPointRho).re > 0 := by
  rw [fdBoundary_H_seg2 H (not_le.mpr ht1) ht2]
  simp only [ellipticPointRho, ellipticPointRho', UpperHalfPlane.coe_mk]
  set θ : ℝ := Real.pi / 3 + (t - 1) * (Real.pi / 2 - Real.pi / 3) with hθ_def
  rw [show (↑Real.pi / 3 + (↑t - 1) * (↑Real.pi / 2 - ↑Real.pi / 3)) * I =
    (↑θ : ℂ) * I by simp only [hθ_def]; push_cast; ring, Complex.exp_ofReal_mul_I, re_arc_sub_rho]
  have hcos : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by simp only [hθ_def]; nlinarith [Real.pi_pos],
      by simp only [hθ_def]; nlinarith [Real.pi_pos]⟩
  linarith

/-- On seg 2 (t ∈ (2, 3)): `γ(t) - ρ` has `re = cos(θ(t)) + 1/2 > 0` since
    `θ ∈ (π/2, 2π/3)` gives `cos ∈ (-1/2, 0)` hence `re ∈ (0, 1/2)`.
@isnad1 id=lt.2h2v.s5.e6ea57e9e1f4 from=translated src=- shape=6c58f908 vocab=b04880a4
-/
theorem _root_.Tengoku.Leanmodularforms.fdBoundary_H_sub_rho_seg2_re (H : ℝ) {t : ℝ} (ht2 : 2 < t) (ht3 : t < 3) :
    (fdBoundary_H H t - ellipticPointRho).re > 0 := by
  rw [fdBoundary_H_seg3 H (by linarith) (by linarith) (le_of_lt ht3)]
  simp only [ellipticPointRho, ellipticPointRho', UpperHalfPlane.coe_mk]
  set θ : ℝ := Real.pi / 2 + (t - 2) * (2 * Real.pi / 3 - Real.pi / 2) with hθ_def
  rw [show (↑Real.pi / 2 + (↑t - 2) * (2 * ↑Real.pi / 3 - ↑Real.pi / 2)) * I =
    (↑θ : ℂ) * I by simp only [hθ_def]; push_cast; ring, Complex.exp_ofReal_mul_I, re_arc_sub_rho]
  have hcos_gt : Real.cos θ > -1 / 2 := by
    have := cos_two_pi_div_three
    rw [show (-1 : ℝ) / 2 = Real.cos (2 * Real.pi / 3) by linarith]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by simp only [hθ_def]; nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos]) (by simp only [hθ_def]; nlinarith [Real.pi_pos])
  linarith

/-- On seg 3 (t ∈ (3, 4]): `γ(t) - ρ = (y(t) - √3/2)I` with `y > √3/2`, so `im > 0`.
@isnad1 id=mem.3h2v.s6.2d5f56d1a670 from=translated src=- shape=647cb63b vocab=eaec8036
-/
theorem _root_.Tengoku.Leanmodularforms.fdBoundary_H_sub_rho_seg3_slitPlane (H : ℝ) (hH : Real.sqrt 3 / 2 < H)
    {t : ℝ} (ht3 : 3 < t) (ht4 : t ≤ 4) :
    fdBoundary_H H t - ellipticPointRho ∈ slitPlane := by
  have h_diff : fdBoundary_H H t - (ellipticPointRho : ℂ) =
      ↑((t - 3) * (H - Real.sqrt 3 / 2)) * I := by
    rw [fdBoundary_H_seg4 H (by linarith) (by linarith) (by linarith) ht4]
    simp only [ellipticPointRho, ellipticPointRho', UpperHalfPlane.coe_mk]; push_cast; ring
  rw [h_diff, Complex.mem_slitPlane_iff]; right
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  nlinarith

/-- On seg 4: `γ(t) - ρ` has `im = H - √3/2 > 0` for `H > √3/2`.
@isnad1 id=mem.3h2v.s6.108429c53235 from=translated src=- shape=647cb63b vocab=eaec8036
-/
theorem _root_.Tengoku.Leanmodularforms.fdBoundary_H_sub_rho_seg4_slitPlane (H : ℝ) (hH : Real.sqrt 3 / 2 < H)
    {t : ℝ} (ht4 : 4 < t) (_ht5 : t ≤ 5) :
    fdBoundary_H H t - ellipticPointRho ∈ slitPlane := by
  have h_diff : fdBoundary_H H t - (ellipticPointRho : ℂ) =
      ↑(t - 4) + ↑(H - Real.sqrt 3 / 2) * I := by
    rw [fdBoundary_H_seg5 H (by linarith) (by linarith) (by linarith) (by linarith)]
    simp only [ellipticPointRho, ellipticPointRho', UpperHalfPlane.coe_mk]; push_cast; ring
  rw [h_diff, Complex.mem_slitPlane_iff]; right
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re]
  linarith

/-- Combined: `γ(t) - ρ ∈ slitPlane` for all `t ∈ [0, 5]` with `t ≠ 3`.
@isnad1 id=mem.3h2v.s6.5af423da3976 from=translated src=- shape=ebb68f97 vocab=02f72fd5
-/
theorem _root_.Tengoku.Leanmodularforms.fdBoundary_H_sub_rho_slitPlane (H : ℝ) (hH : Real.sqrt 3 / 2 < H)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 5) (hne : t ≠ 3) :
    fdBoundary_H H t - ellipticPointRho ∈ slitPlane := by
  rcases le_or_gt t 1 with h1 | h1
  · exact fdBoundary_H_sub_rho_seg0_slitPlane H h1
  · rcases le_or_gt t 2 with h2 | h2
    · exact Complex.mem_slitPlane_iff.mpr (Or.inl (fdBoundary_H_sub_rho_seg1_re H h1 h2))
    · rcases lt_or_ge t 3 with h3 | h3
      · exact Complex.mem_slitPlane_iff.mpr (Or.inl (fdBoundary_H_sub_rho_seg2_re H h2 h3))
      · rcases eq_or_lt_of_le h3 with h3eq | h3lt
        · exact absurd h3eq.symm hne
        · rcases le_or_gt t 4 with h4 | h4
          · exact fdBoundary_H_sub_rho_seg3_slitPlane H hH h3lt h4
          · exact fdBoundary_H_sub_rho_seg4_slitPlane H hH h4 ht.2

private lemma g_seg3_value (H : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    fdBoundary_H H (3 + δ) - ellipticPointRho = ↑(δ * (H - Real.sqrt 3 / 2)) * I := by
  rw [fdBoundary_H_seg4 H (by linarith) (by linarith) (by linarith) (by linarith : 3 + δ ≤ 4)]
  simp only [ellipticPointRho, ellipticPointRho', UpperHalfPlane.coe_mk]; push_cast; ring

/-- The `arg` of the approach direction from the right (seg 3 side) at `ρ`.
    `γ(3+δ) - ρ = δ(H-√3/2)I`, so `arg = π/2` (exact, not just limit).
@isnad1 id=eq.3h2v.s6.35b3c0f55fa0 from=translated src=- shape=6c5af8bf vocab=09aaa465
-/
theorem _root_.Tengoku.Leanmodularforms.arg_approach_rho_right (H : ℝ) (hH : Real.sqrt 3 / 2 < H)
    {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1) :
    (fdBoundary_H H (3 + δ) - ellipticPointRho).arg = Real.pi / 2 := by
  rw [g_seg3_value H hδ hδ4]; exact arg_ofReal_mul_I (by nlinarith)

private def δ_L_rho : ℝ → ℝ := fun ε => 12 / Real.pi * Real.arcsin (ε / 2)

private def δ_R_rho (H : ℝ) : ℝ → ℝ := fun ε => ε / (H - Real.sqrt 3 / 2)

end
-- Tengoku: root names of this library moved to Tengoku.Leanmodularforms so they do not collide with other libraries (generated)
