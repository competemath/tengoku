import Tengoku.Nlalib.NLAlib.ForMathlib.Combinatorics.Hall.WeightedDecomposition
import Tengoku.Seed.Analysis.MeanInequalities

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Products of stochastic matrix-vector coordinates

A doubly stochastic matrix increases the product of positive coordinates.
Combining weighted AM--GM with finite balanced extraction gives the sharp
near-stochastic product lower bound used in GGOW, *Operator scaling: theory
and applications*, arXiv:1511.03730v4, Lemmas 3.2 and 3.4.

All statements are about actual matrix-vector products. No capacity
minimizer, permanent, or scaling algorithm is assumed.
-/

noncomputable section

open scoped BigOperators Matrix
open Finset

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

end Matrix
