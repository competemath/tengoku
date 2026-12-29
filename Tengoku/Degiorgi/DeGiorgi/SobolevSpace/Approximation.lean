import Tengoku.Degiorgi.DeGiorgi.SobolevSpace.Witnesses

/-!
# Chapter 02: Sobolev Approximation Layer

This module packages cutoffs, zero-extension, convolution smoothing, and the
whole-space approximation results used downstream.
-/

noncomputable section

open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

private noncomputable def shrinkingBump (n : ℕ) : ContDiffBump (0 : E) where
  rIn := (((n : ℝ) + 1)⁻¹) / 2
  rOut := ((n : ℝ) + 1)⁻¹
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hr_pos : 0 < (((n : ℝ) + 1)⁻¹ : ℝ) := by positivity
    nlinarith

end DeGiorgi
