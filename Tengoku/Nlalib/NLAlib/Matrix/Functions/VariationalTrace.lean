import Tengoku.Nlalib.NLAlib.Matrix.Functions.EntropyNonnegative
import Tengoku.Seed.Tactic.Linarith

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/
namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
/-!
# Lemma 8.1.6 — Attained variational formula for trace

Main declaration: `NLAlib.isGreatest_variational_trace`.

Atlas: `operator-monotone-convex` (step of Lieb's theorem).

Source: Joel A. Tropp, An Introduction to Matrix Concentration Inequalities, arXiv:1501.01571v1 (7 January 2015); https://arxiv.org/abs/1501.01571v1; Lemma 8.1.6 and its attainment observation, printed p. 121.
-/
open scoped Matrix.Norms.L2Operator ComplexOrder
open Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
