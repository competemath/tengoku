module

public import Tengoku
public import Tengoku.SpherePackingOrig.SpherePacking.ForMathlib.ENat

/-!
# Extended Cardinality

Auxiliary lemmas about `Set.encard` and infinite sums over `ℕ∞`.
-/

@[expose] public section
namespace Tengoku.SpherePackingOrig end Tengoku.SpherePackingOrig open Tengoku.SpherePackingOrig 
-- TODO (BM): make `Scott` a def so we don't end up with a weird topology on ENat

/-!
The contents of this section are taken from mathlib4 PR #23503 by Peter Nelson, and should be
removed once that PR is merged.
-/

namespace ENat

open Function Set

section tsum

variable {ι : Sort*} {α β : Type*} {f g : α → ℕ∞} {s t : Set α}

/--
@isnad1 id=hassum.0h2v.s5.568b2c77546c from=translated src=- shape=b9e13458 vocab=3967b178
-/
protected theorem hasSum : HasSum f (⨆ s : Finset α, ∑ a ∈ s, f a) :=
  tendsto_atTop_iSup fun _ _ ↦ Finset.sum_le_sum_of_subset

/--
@isnad1 id=summable.0h2v.s4.f921cddd6ab8 from=translated src=- shape=18716b26 vocab=469213be
-/
@[simp] protected theorem summable : Summable f :=
  ⟨_, ENat.hasSum⟩

/--
@isnad1 id=eq.0h2v.s5.f4e7f5c2bf88 from=translated src=- shape=fb94cc2e vocab=9ac563aa
-/
protected theorem tsum_eq_iSup_sum : ∑' x, f x = (⨆ s : Finset α, ∑ a ∈ s, f a) :=
  ENat.hasSum.tsum_eq

/--
@isnad1 id=eq.0h3v.s6.d597407de2f8 from=translated src=- shape=f6b58dd4 vocab=69c2ab8b
-/
protected theorem tsum_comm {f : α → β → ℕ∞} : ∑' (a) (b), f a b = ∑' (b) (a), f a b :=
  Summable.tsum_comm' ENat.summable (fun _ ↦ ENat.summable) fun _ ↦ ENat.summable

/--
@isnad1 id=eq.0h3v.s6.358bb08fdb0c from=translated src=- shape=d1410992 vocab=3a1542f9
-/
protected theorem tsum_prod {f : α → β → ℕ∞} : ∑' p : α × β, f p.1 p.2 = ∑' (a) (b), f a b :=
  Summable.tsum_prod' ENat.summable fun _ ↦ ENat.summable

/--
@isnad1 id=eq.0h3v.s6.49bba2b21a85 from=translated src=- shape=30407e82 vocab=2626f3ee
-/
protected theorem tsum_add : ∑' a, (f a + g a) = ∑' a, f a + ∑' a, g a :=
  Summable.tsum_add ENat.summable ENat.summable

/--
@isnad1 id=le.1h3v.s5.d7934828f519 from=translated src=- shape=791d3ddb vocab=63fe326a
-/
protected theorem tsum_le_tsum (h : f ≤ g) : ∑' a, f a ≤ ∑' a, g a :=
  Summable.tsum_le_tsum h ENat.summable ENat.summable

/--
@isnad1 id=le.0h3v.s5.b2e659cf1e12 from=translated src=- shape=e6e55e8d vocab=d8b79746
-/
protected theorem sum_le_tsum {f : α → ℕ∞} (s : Finset α) : ∑ x ∈ s, f x ≤ ∑' x, f x :=
  Summable.sum_le_tsum s (fun _ _ ↦ zero_le) ENat.summable

/--
@isnad1 id=le.0h3v.s4.bf57f9e1746a from=translated src=- shape=e0e7aa22 vocab=63fe326a
-/
protected theorem le_tsum (a : α) : f a ≤ ∑' a, f a :=
  Summable.le_tsum' ENat.summable a

/--
@isnad1 id=le.1h4v.s5.4707d0ffda78 from=translated src=- shape=a2043ce0 vocab=6357c856
-/
protected theorem le_tsum_of_mem {s : Set α} {a : α} (ha : a ∈ s) : f a ≤ ∑' x : s, f x :=
  ENat.le_tsum (f := fun x : s ↦ f x) (⟨a,ha⟩ : s)

/--
@isnad1 id=iff.0h2v.s5.dbf4c7f9cbe5 from=translated src=- shape=49e7d493 vocab=69c2ab8b
-/
@[simp] protected theorem tsum_eq_zero : ∑' i, f i = 0 ↔ ∀ i, f i = 0 :=
  Summable.tsum_eq_zero_iff ENat.summable

/--
@isnad1 id=eq.1h2v.s5.a842a3ae3416 from=translated src=- shape=5a9a4d0e vocab=c1178747
-/
protected theorem tsum_eq_top_of_eq_top : (∃ a, f a = ⊤) → ∑' a, f a = ⊤
  | ⟨a, ha⟩ => top_unique <| ha ▸ ENat.le_tsum a

/--
@isnad1 id=eq.1h3v.s6.ce3372d5f031 from=translated src=- shape=a5896df4 vocab=1c599a81
-/
protected theorem tsum_subtype_eq_top_of_eq_top {s : Set α} (h : ∃ a ∈ s, f a = ⊤) :
    ∑' a : s, f a = ⊤ :=
  let ⟨a, ha, has⟩ := h
  ENat.tsum_eq_top_of_eq_top ⟨⟨a, ha⟩, has⟩

/--
@isnad1 id=eq.1h4v.s7.79ee39ac1530 from=translated src=- shape=65bdd50b vocab=7eb3e1a3
-/
protected theorem tsum_subtype_union_disjoint {s t : Set α} (hd : Disjoint s t) :
    ∑' (x : ↑(s ∪ t)), f x = ∑' (x : s), f x + ∑' (x : t), f x :=
  Summable.tsum_union_of_disjoint hd ENat.summable ENat.summable

/--
@isnad1 id=le.1h4v.s6.c180607ef6ff from=translated src=- shape=34092bd8 vocab=6357c856
-/
protected theorem tsum_subtype_le_of_subset {s t : Set α} (h : s ⊆ t) :
    ∑' (x : s), f x ≤ ∑' (x : t), f x := by
  rw [← Set.sdiff_union_of_subset h, ENat.tsum_subtype_union_disjoint disjoint_sdiff_left]
  exact le_add_self

/--
@isnad1 id=le.0h4v.s7.b371ab792d8d from=translated src=- shape=0431d78d vocab=b127ae80
-/
protected theorem tsum_subtype_union_le (s t : Set α) :
    ∑' (x : ↑(s ∪ t)), f (x : α) ≤ ∑' (x : s), f x + ∑' (x : t), f x := by
  rw [← Set.sdiff_union_self, ENat.tsum_subtype_union_disjoint disjoint_sdiff_left]
  exact add_le_add_left (ENat.tsum_subtype_le_of_subset Set.sdiff_subset) _

/--
@isnad1 id=eq.1h4v.s6.0d66327bd3a1 from=translated src=- shape=1914c7cd vocab=535ed59b
-/
protected theorem tsum_subtype_insert {s : Set α} {a : α} (h : a ∉ s) :
    ∑' (x : ↑(insert a s)), f x = f a + ∑' (x : s), f x := by
  rw [← singleton_union, ENat.tsum_subtype_union_disjoint, tsum_singleton]
  rwa [disjoint_singleton_left]

/--
@isnad1 id=eq.2h3v.s6.c6a3ce029909 from=translated src=- shape=3bf7a5d6 vocab=f96f71df
-/
protected theorem tsum_sub (hfin : ∑' a, g a ≠ ⊤) (h : g ≤ f) :
    ∑' a, (f a - g a) = ∑' a, f a - ∑' a, g a := by
  rw [← add_left_inj_of_ne_top hfin, ← ENat.tsum_add,
    tsum_congr (fun i ↦ tsub_add_cancel_of_le (h i)), tsub_add_cancel_of_le (ENat.tsum_le_tsum h)]

/--
@isnad1 id=eq.0h3v.s6.acef6dfb50a7 from=translated src=- shape=a9a33f80 vocab=137d2974
-/
protected theorem mul_tsum (c : ℕ∞) : c * ∑' a, f a = ∑' a, c * f a := by
  simp_rw [ENat.tsum_eq_iSup_sum, ENat.mul_iSup, Finset.mul_sum]

/--
@isnad1 id=eq.0h3v.s6.97d442837199 from=translated src=- shape=60703307 vocab=137d2974
-/
protected theorem tsum_mul (c : ℕ∞) : (∑' a, f a) * c = ∑' a, f a * c := by
  simp_rw [ENat.tsum_eq_iSup_sum, ENat.iSup_mul, Finset.sum_mul]

/--
@isnad1 id=ex.1h3v.s5.e04f527f93ba from=translated src=- shape=f1964a3a vocab=2da6a79f
-/
theorem _root_.Set.Infinite.exists_finite_subset_encard_gt (hs : s.Infinite) (b : ℕ) :
    ∃ t ⊆ s, b < t.encard ∧ t.Finite := by
  obtain ⟨t, hts, hcard⟩ := hs.exists_subset_card_eq (b + 1)
  exact ⟨t, by simpa, by simp [encard_coe_eq_coe_finsetCard, hcard, Nat.cast_lt, - Nat.cast_add]⟩

-- `ENat.add_eq_top` is now in mathlib (a `@[simp]` `ℕ∞` specialisation of `WithTop.add_eq_top`).
-- `add_ne_top` is kept as an `ℕ∞` specialisation because the general `WithTop` lemma does not fire
-- on the `ℕ∞` addition syntactically; the `@[simp]` `add_eq_top` above powers its `by simp` proof.
/--
@isnad1 id=iff.0h2v.s5.a235ececf6ca from=translated src=- shape=92e3dcd0 vocab=5eaa51e5
-/
theorem add_ne_top {x y : ℕ∞} : x + y ≠ ⊤ ↔ x ≠ ⊤ ∧ y ≠ ⊤ :=
  by simp

/--
@isnad1 id=iff.1h3v.s6.b72acaf18475 from=translated src=- shape=f49195b9 vocab=a8ce7125
-/
protected theorem tsum_subtype_eq_top_iff_of_finite (hs : s.Finite) :
    ∑' (x : s), f x = ⊤ ↔ ∃ a ∈ s, f a = ⊤ := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert a s₀ has₀ hs₀ ih => simp [ENat.tsum_subtype_insert has₀, ih]

/--
@isnad1 id=eq.1h2v.s5.7e0e6bd8024f from=translated src=- shape=e896d06d vocab=cea1a7d6
-/
protected theorem tsum_eq_top_of_support_infinite (hf : f.support.Infinite) : ∑' a, f a = ⊤ := by
  rw [ENat.tsum_eq_iSup_sum, iSup_eq_top]
  intro b hb
  lift b to ℕ using hb.ne
  obtain ⟨t, htf, hbt, hfin⟩ := hf.exists_finite_subset_encard_gt b
  refine ⟨hfin.toFinset, hbt.trans_le ?_⟩
  rw [hfin.encard_eq_coe_toFinset_card, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  simp only [Nat.cast_one, Order.one_le_iff_ne_zero]
  exact htf <| by simpa using hi

/--
@isnad1 id=eq.1h2v.s5.0d88e5940c0e from=translated src=- shape=afc300db vocab=338c8969
-/
protected theorem tsum_const_eq_top {ι : Type*} [Infinite ι] {c : ℕ∞} (hc : c ≠ 0) :
    ∑' (_ : ι), c = ⊤ :=
  ENat.tsum_eq_top_of_support_infinite <| by rwa [Function.support_const hc, infinite_univ_iff]

/--
@isnad1 id=iff.0h2v.s5.5bbb04ebf116 from=translated src=- shape=9b560d7c vocab=cea1a7d6
-/
protected theorem tsum_eq_top_iff : ∑' a, f a = ⊤ ↔ f.support.Infinite ∨ ∃ a, f a = ⊤ := by
  rw [iff_def, or_imp, and_iff_right ENat.tsum_eq_top_of_support_infinite, or_iff_not_imp_left,
    not_infinite]
  refine ⟨fun htop hfin ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · rw [← tsum_subtype_support, ENat.tsum_subtype_eq_top_iff_of_finite hfin] at htop
    exact Exists.elim htop <| fun a h ↦ ⟨a, h.2⟩
  rw [← top_le_iff, ← ha]
  exact ENat.le_tsum a

/--
@isnad1 id=iff.0h3v.s6.1f8dbf3d9f2a from=translated src=- shape=3acbf2de vocab=54eedb12
-/
protected theorem tsum_subtype_eq_top_iff {s : Set α} :
    ∑' (a : s), f a = ⊤ ↔ (s ∩ f.support).Infinite ∨ ∃ a ∈ s, f a = ⊤ := by
  simp only [ENat.tsum_eq_top_iff, Subtype.exists, exists_prop]
  apply or_congr _ Iff.rfl
  have heq : Subtype.val '' (support fun a : s ↦ f ↑a) = s ∩ support f := by
    ext x
    simp only [Set.mem_image, Function.mem_support, Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨a, ha⟩, hfa, hax⟩; exact ⟨hax ▸ ha, hax ▸ hfa⟩
    · rintro ⟨hx, hfx⟩; exact ⟨⟨x, hx⟩, hfx, rfl⟩
  rw [← heq, Set.infinite_image_iff Subtype.val_injective.injOn]

/--
@isnad1 id=eq.1h3v.s5.3f3a3195ae72 from=translated src=- shape=10c4a353 vocab=54eedb12
-/
protected theorem tsum_subtype_eq_top_of_inter_support_infinite {s : Set α}
    (hf : (s ∩ f.support).Infinite) : ∑' (a : s), f a = ⊤ :=
  ENat.tsum_subtype_eq_top_iff.2 <| Or.inl hf

/--
@isnad1 id=eq.2h3v.s5.cb14534321d3 from=translated src=- shape=7e3522d9 vocab=77794393
-/
protected theorem tsum_subtype_const_eq_top_of_ne_zero {s : Set α} (hs : s.Infinite) {c : ℕ∞}
    (hc : c ≠ 0) : ∑' (_ : s), c = ⊤ :=
  ENat.tsum_subtype_eq_top_of_inter_support_infinite (f := fun _ ↦ c)
    <| by rwa [support_const hc, inter_univ]

/--
@isnad1 id=le.1h4v.s5.65a20bd62f7e from=translated src=- shape=eb94fdcb vocab=c47d2b8b
-/
protected theorem tsum_comp_le_tsum_of_injective {f : α → β} (hf : Injective f) (g : β → ℕ∞) :
    ∑' x, g (f x) ≤ ∑' y, g y :=
  Summable.tsum_le_tsum_of_inj f hf (fun _ _ ↦ zero_le) (fun _ ↦ le_rfl)
    ENat.summable ENat.summable

/--
@isnad1 id=le.1h4v.s5.1fefa6e03d06 from=translated src=- shape=e79788d5 vocab=f5f906b2
-/
protected theorem tsum_le_tsum_comp_of_surjective {f : α → β} (hf : Surjective f) (g : β → ℕ∞) :
    ∑' y, g y ≤ ∑' x, g (f x) :=
  calc ∑' y, g y = ∑' y, g (f (surjInv hf y)) := by simp only [surjInv_eq hf]
    _ ≤ ∑' x, g (f x) := ENat.tsum_comp_le_tsum_of_injective (injective_surjInv hf) (fun a ↦ g (f a))

/--
@isnad1 id=eq.1h4v.s5.f67d37296004 from=translated src=- shape=eb94fdcb vocab=c16bd423
-/
protected theorem tsum_comp_eq_tsum_of_bijective {f : α → β} (hf : f.Bijective) (g : β → ℕ∞) :
    ∑' x, g (f x) = ∑' y, g y :=
  (ENat.tsum_comp_le_tsum_of_injective hf.injective g).antisymm
    (ENat.tsum_le_tsum_comp_of_surjective hf.surjective g)

/--
@isnad1 id=eq.0h4v.s5.f931215cd22f from=translated src=- shape=2c5b48d5 vocab=eb81ac1e
-/
protected theorem tsum_comp_eq_tsum_of_equiv (e : α ≃ β) (g : β → ℕ∞) :
    ∑' x, g (e x) = ∑' y, g y := by
  rw [ENat.tsum_comp_eq_tsum_of_bijective e.bijective]

/--
@isnad1 id=le.1h4v.s6.c180607ef6ff from=translated src=- shape=34092bd8 vocab=6357c856
-/
protected theorem tsum_subtype_mono (f : α → ℕ∞) {s t : Set α} (h : s ⊆ t) :
    ∑' x : s, f x ≤ ∑' x : t, f x :=
  ENat.tsum_comp_le_tsum_of_injective (inclusion_injective h) (fun x : t ↦ f x)

/--
@isnad1 id=eq.0h3v.s6.91f6da6eb5d2 from=translated src=- shape=82beb0b4 vocab=1ef1a5db
-/
protected theorem tsum_subtype_sigma {β : α → Type*} (f : ∀ a, β a → ℕ∞) :
    ∑' p : Σa, β a, f p.1 p.2 = ∑' (a) (b), f a b :=
  Summable.tsum_sigma' (f := fun p : Σ a, β a ↦ f p.1 p.2) (fun _ ↦ ENat.summable) ENat.summable

/--
@isnad1 id=eq.0h3v.s6.347fb03028f8 from=translated src=- shape=088bcd6a vocab=59a87ca3
-/
protected theorem tsum_subtype_sigma' {β : α → Type*} (f : (Σ a, β a) → ℕ∞) :
    ∑' p : Σ a, β a, f p = ∑' (a) (b), f ⟨a, b⟩ :=
  Summable.tsum_sigma' (f := f) (fun _ ↦ ENat.summable) ENat.summable

variable {ι : Type*}

set_option maxHeartbeats 800000 in
/--
@isnad1 id=le.0h4v.s6.5bb69251791f from=translated src=- shape=826fde49 vocab=c194cbea
-/
protected theorem tsum_subtype_iUnion_le_tsum (f : α → ℕ∞) (t : ι → Set α) :
    ∑' x : ⋃ i, t i, f x ≤ ∑' i, ∑' x : (t i), f x :=
  calc ∑' x : ⋃ i, t i, f x ≤ ∑' x : Σ i, t i, f x.2 :=
    ENat.tsum_le_tsum_comp_of_surjective (sigmaToiUnion_surjective t) (fun x : ⋃ i, t i ↦ f x)
  _ = ∑' i, ∑' x : t i, f x := ENat.tsum_subtype_sigma' (fun p : Σ i, t i ↦ f p.2)

set_option maxHeartbeats 800000 in
/--
@isnad1 id=le.0h5v.s8.4f4bdff38e1e from=translated src=- shape=37ad1b68 vocab=c194cbea
-/
protected theorem tsum_subtype_biUnion_le_tsum (f : α → ℕ∞) (s : Set ι) (t : ι → Set α) :
    ∑' x : ⋃ i ∈ s , t i, f x ≤ ∑' i : s, ∑' x : t i, f x :=
  calc ∑' x : ⋃ i ∈ s, t i, f x = ∑' x : ⋃ i : s, t i, f x := by rw [tsum_congr_subtype]; simp
  _ ≤ ∑' i : s, ∑' x : t i, f x := ENat.tsum_subtype_iUnion_le_tsum f (fun i : s ↦ t i)

/--
@isnad1 id=le.0h5v.s7.8cdbcc3a9940 from=translated src=- shape=40a51320 vocab=c51ce771
-/
protected theorem tsum_subtype_biUnion_le (f : α → ℕ∞) (s : Finset ι) (t : ι → Set α) :
    ∑' x : ⋃ i ∈ s, t i, f x ≤ ∑ i ∈ s, ∑' x : t i, f x :=
  (ENat.tsum_subtype_biUnion_le_tsum f (SetLike.coe s) t).trans_eq <|
    Finset.tsum_subtype s fun i ↦ ∑' x : t i, f x

/--
@isnad1 id=le.0h4v.s7.ef09a8cc487a from=translated src=- shape=6f39387d vocab=02086471
-/
protected theorem tsum_subtype_iUnion_le [Fintype ι] (f : α → ℕ∞) (t : ι → Set α) :
    ∑' x : ⋃ i, t i, f x ≤ ∑ i, ∑' x : t i, f x := by
  have : ∑ i, ∑' x : t i, f x = ∑' i, ∑' x : t i, f x := by rw [tsum_fintype]
  exact this ▸ ENat.tsum_subtype_iUnion_le_tsum f t

set_option maxHeartbeats 800000 in
/--
@isnad1 id=eq.1h4v.s7.9f9cff1929da from=translated src=- shape=7c37d2f0 vocab=6a95ca7f
-/
theorem tsum_subtype_iUnion_eq_tsum (f : α → ℕ∞) (t : ι → Set α) (ht : Pairwise (Disjoint on t)) :
    ∑' x : ⋃ i, t i, f x = ∑' i, ∑' x : t i, f x :=
  calc ∑' x : ⋃ i, t i, f x = ∑' x : Σ i, t i, f x.2 :=
    (ENat.tsum_comp_eq_tsum_of_bijective (sigmaToiUnion_bijective t (fun _ _ hij ↦ ht hij)) (fun x : ⋃ i, t i ↦ f x)).symm
    _ = _ := ENat.tsum_subtype_sigma' (fun p : Σ i, t i ↦ f p.2)

end tsum

end ENat

open Function

/--
@isnad1 id=eq.1h3v.s6.650dc8e5d186 from=translated src=- shape=cdeb1089 vocab=e4f82299
-/
theorem Set.encard_iUnion_of_pairwiseDisjoint {ι α : Type*} {s : ι → Set α}
    (hs : Set.PairwiseDisjoint Set.univ s) : (⋃ i, s i).encard = ∑' i, (s i).encard := by
  have : Pairwise (Disjoint on s) := by
    rwa [Set.PairwiseDisjoint, Set.pairwise_univ] at hs
  have := ENat.tsum_subtype_iUnion_eq_tsum (fun x => 1) s this
  simp only [ENat.tsum_set_one] at this
  exact this
-- Tengoku: root names of this library moved to Tengoku.SpherePackingOrig so they do not collide with other libraries (generated)
