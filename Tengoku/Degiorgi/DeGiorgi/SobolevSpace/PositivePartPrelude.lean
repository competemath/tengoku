import Tengoku.Degiorgi.DeGiorgi.SobolevSpace.Approximation

/-!
# Chapter 02: Sobolev Positive-Part Prelude

This module contains the small `L²` lemmas about positive-part truncation that
remain attached to the Sobolev layer.
-/

noncomputable section

open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ## Initial Positive-Part Infrastructure -/

end DeGiorgi
