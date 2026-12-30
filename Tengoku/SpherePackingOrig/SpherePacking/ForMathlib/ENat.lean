module

public import Tengoku

/-!
# Extended Naturals

Auxiliary lemmas about infinite sums over `ℕ∞`.
-/

@[expose] public section
namespace Tengoku.SpherePackingOrig end Tengoku.SpherePackingOrig open Tengoku.SpherePackingOrig 
/--
@isnad1 id=eq.0h2v.s5.36fe3fdd7c85 from=translated src=- shape=b8f0cc5b vocab=698cdd53
-/
theorem ENat.tsum_const {α : Type*} (c : ENat) :
    ∑' (_ : α), c = ENat.card α * c := by
  obtain rfl | hc := eq_or_ne c 0
  · simp
  obtain hfin | hinf := fintypeOrInfinite α
  · simp [tsum_fintype]
  · simp only [card_eq_top_of_infinite]
    apply HasSum.tsum_eq _
    change Filter.Tendsto _ _ _
    simp only [Finset.sum_const, nsmul_eq_mul, ne_eq, hc, not_false_eq_true, top_mul]
    rw [tendsto_nhds_top_iff_natCast_lt]
    intro n
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq α (n + 1)
    filter_upwards [Filter.eventually_ge_atTop s]
    intro t ht
    calc
      (n : ℕ∞) < s.card := by simp only [Nat.cast_lt, hs, Nat.lt_succ_self n]
      _ ≤ t.card := by simpa using Finset.card_le_card ht
      _ = t.card * 1 := by simp
      _ ≤ t.card * c := mul_le_mul_right (Order.one_le_iff_ne_zero.2 hc) _

/--
@isnad1 id=eq.0h3v.s5.80a6219730ec from=translated src=- shape=d8f5658e vocab=6c152287
-/
theorem ENat.tsum_set_const {α : Type*} (s : Set α) (c : ENat) :
    ∑' (_ : s), c = s.encard * c := by
  rw [ENat.tsum_const, Set.encard]

/--
@isnad1 id=eq.0h1v.s4.a4884e2de424 from=translated src=- shape=07f3301c vocab=39092b71
-/
theorem ENat.tsum_one {α : Type*} : ∑' (_ : α), 1 = ENat.card α := by simp [ENat.tsum_const]

/--
@isnad1 id=eq.0h2v.s5.ddb65f989000 from=translated src=- shape=86c6a7b3 vocab=8ba093d3
-/
theorem ENat.tsum_set_one {α : Type*} (s : Set α) : ∑' (_ : s), 1 = s.encard := by
  rw [ENat.tsum_one, Set.encard]
-- Tengoku: root names of this library moved to Tengoku.SpherePackingOrig so they do not collide with other libraries (generated)
