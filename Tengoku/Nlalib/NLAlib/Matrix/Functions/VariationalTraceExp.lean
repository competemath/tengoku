import Tengoku.Nlalib.NLAlib.Matrix.Functions.VariationalTrace
import Tengoku.Nlalib.NLAlib.Matrix.Functions.ExpLogPosDef
import Tengoku.Seed.Tactic.Ring

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/
namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
/-!
# Equation 8.1.2 — Variational trace exponential

Main declaration: `NLAlib.isGreatest_variational_traceExp`.

Atlas: `operator-monotone-convex` (step of Lieb's theorem).

Source: Joel A. Tropp, An Introduction to Matrix Concentration Inequalities, arXiv:1501.01571v1 (7 January 2015); https://arxiv.org/abs/1501.01571v1; Equation (8.1.2), together with the attainment in Lemma 8.1.6, printed p. 121.
-/
open scoped Matrix.Norms.L2Operator ComplexOrder
open Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
