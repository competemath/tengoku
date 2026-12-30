import Tengoku.Nlalib.NLAlib.Matrix.Functions.GeneralizedKlein
import Tengoku.Seed.Tactic.FinCases
import Tengoku.Seed.Tactic.Linarith
import Tengoku.Seed.Tactic.FieldSimp

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/
namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
/-!
# Proposition 8.1.3 — Matrix relative entropy is nonnegative

Main declaration: `NLAlib.relativeEntropy_nonneg`.

Atlas: `operator-monotone-convex`.

Source: Joel A. Tropp, An Introduction to Matrix Concentration Inequalities, arXiv:1501.01571v1 (7 January 2015); https://arxiv.org/abs/1501.01571v1; Proposition 8.1.3 and Section 8.3.5, printed pp. 120 and 126.
-/
open scoped Matrix.Norms.L2Operator ComplexOrder
open Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
