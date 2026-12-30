import Tengoku.Seed.Algebra.Order.Chebyshev
import Tengoku.Seed.Analysis.Normed.Group.Basic

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# The squared norm of a finite sum

`‖∑ a ∈ s, z a‖ ^ 2 ≤ #s * ∑ a ∈ s, ‖z a‖ ^ 2` in any seminormed additive group
(`norm_sum_sq_le_card_mul_sum_norm_sq`): the triangle inequality followed by the Cauchy--Schwarz
bound `sq_sum_le_card_mul_sum_sq` on the norms.

Source: generalises `SparseFockFormal.DirectionalConcrete.normSq_sum_le_card` (stated there for
Euclidean coordinates), commit b9da2b5d96e5fd70252e9c6551aefc92643e7d0b; supports `sparse-ose`.
-/
namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
namespace Tengoku.Nlalib.NLAlib

/-- The squared norm of a finite sum is at most the number of terms times the sum of the squared
norms.

Source: generalises `SparseFockFormal.DirectionalConcrete.normSq_sum_le_card`,
b9da2b5d96e5fd70252e9c6551aefc92643e7d0b; supports `sparse-ose`.
@isnad1 id=le.0h4v.s6.33a89e044d95 from=translated src=- shape=7a50772d vocab=8690a59d
-/
theorem norm_sum_sq_le_card_mul_sum_norm_sq {α E : Type*} [SeminormedAddCommGroup E]
    (s : Finset α) (z : α → E) :
    ‖∑ a ∈ s, z a‖ ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, ‖z a‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s z) 2).trans sq_sum_le_card_mul_sum_sq

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
