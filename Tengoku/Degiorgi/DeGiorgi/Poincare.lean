import Tengoku.Degiorgi.DeGiorgi.Common
import Tengoku.Degiorgi.DeGiorgi.WholeSpaceSobolev

noncomputable section

open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

noncomputable def C_poinc_val (d : ℕ) : ℝ :=
  2 ^ (d + 1) * d

/-- Pointwise Euclidean norm of the classical gradient of a smooth scalar
function, written in coordinates. This matches the weak-gradient norm used in
the Sobolev witness layer for smooth functions.-/
noncomputable def smoothGradNorm (u : E → ℝ) : E → ℝ :=
  fun x => ‖WithLp.toLp 2 (fun i => (fderiv ℝ u x) (EuclideanSpace.single i 1))‖

end DeGiorgi
