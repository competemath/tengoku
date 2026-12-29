import Tengoku.Degiorgi.DeGiorgi.WeakFormulation.SmoothTests
import Tengoku

/-!
# Weak Formulation: Coefficient Operator

This module develops the `L²` coefficient action, the induced bilinear form on
closure of smooth gradient subspaces, and the bridge back to the Sobolev
bilinear form.
-/

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => AmbientSpace d

end DeGiorgi
