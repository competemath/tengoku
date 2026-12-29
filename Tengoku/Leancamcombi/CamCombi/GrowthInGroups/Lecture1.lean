/-
Copyright (c) 2024 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Tengoku.Leancamcombi.CamCombi.Util
public import Tengoku

/-!
# Growth in Groups - Lecture 1

This file contains a Lean formalisation of the statements and proofs given in lecture 1 of the ETH
course Growth in Groups lectured by Simon Machado in autumn/winter 2024.

## References

[Lecture notes by Simon Machado](https://sites.google.com/view/simonmachado/teaching)
-/

public section

open Finset Fintype Group MulOpposite Real
open scoped Combinatorics.Additive MatrixGroups Pointwise

namespace GrowthInGroups.Lecture1
variable {G : Type*} [Group G] [DecidableEq G] {A X : Finset G} {n : ℕ} {K : ℝ}

/-- The growth of a set generating an infinite group is at least linear.
@isnad1 id=le.2h3v.s6.ba4fa9c0b2dc from=translated src=- shape=08df5f67 vocab=01628994
-/
lemma fact_1_1_1 [Infinite G] (hX₁ : 1 ∈ X) (hXgen : Subgroup.closure (X : Set G) = ⊤) (n : ℕ) :
    n + 1 ≤ #(X ^ n) := add_one_le_card_pow hX₁ (by simp [hXgen, Set.infinite_univ]) _

/-- The growth of a set is at most exponential.
@isnad1 id=le.0h3v.s6.3292e3f8ce60 from=translated src=- shape=0be281f9 vocab=f87f7621
-/
lemma fact_1_1_2 : #(X ^ n) ≤ #X ^ n := card_pow_le

variable (G) in
/-- A group **has polynomial growth** if any (equivalently, all) of its finite symmetric sets
has polynomial growth.-/
def HasPolynomialGrowth : Prop :=
  ∃ X : Finset G, X⁻¹ = X ∧ Subgroup.closure (X : Set G) = ⊤ ∧ ∃ d, ∀ n ≥ 2, #(X ^ n) ≤ n ^ d

/--
@isnad1 id=le.1h3v.s6.5ff7aff7d128 from=translated src=- shape=d7da14a2 vocab=da949c14
-/
lemma fact_1_3 [Fintype G] (hn : X ^ n = univ) : log (card G) / log #X ≤ n := by
  obtain rfl | hX := X.eq_empty_or_nonempty
  · simp
  refine div_le_of_le_mul₀ (log_nonneg <| by simpa) (by positivity) ?_
  rw [← log_pow, ← Nat.cast_pow, ← card_univ, ← hn]
  gcongr
  exact card_pow_le

open MulAction in
open scoped RightActions in
/-- A non-empty set `A` with no doubling is the coset of a subgroup `H`.

Precisely, `H` can be taken to be the stabiliser of `A` and `A` then is both a left and right coset
of `H`.
@isnad1 id=ex.1h2v.s7.ffbb1607b5ae from=translated src=- shape=7920a56b vocab=bc551e7f
-/
lemma fact_1_10 (hA : #(A * A) ≤ #A) :
    ∃ H : Subgroup G, ∀ a ∈ A, a •> (H : Set G) = A ∧ (H : Set G) <• a = A :=
  ⟨stabilizer G A, fun _a ha ↦
    ⟨smul_stabilizer_of_no_doubling hA ha, op_smul_stabilizer_of_no_doubling hA ha⟩⟩

open scoped Classical RightActions in
/-- A set `A` of tripling strictly less than three halves can be contained in a coset of a subgroup
`H` of size strictly `|H| < 3/2 |A|`.

One can furthermore arrange for `A` to lie in the centraliser of `H`.
@isnad1 id=ex.1h2v.s8.7b6bf1d1249b from=translated src=- shape=4b4a655b vocab=f015bdfa
-/
lemma lemma_1_11 (hA : #(A * A) < (3 / 2 : ℚ) * #A) :
    ∃ (H : Subgroup G) (_ : Fintype H),
      (card H : ℚ≥0) < 3 / 2 * #A ∧ ∀ a ∈ A, (A : Set G) ⊆ a • H ∧ a • (H : Set G) = H <• a :=
  doubling_lt_three_halves hA

end GrowthInGroups.Lecture1
