/-
Copyright (c) 2026 FrenzyMath. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tengoku.ArchonFirstproofResults.FirstProof.FirstProof4.Auxiliary.RealRoots
import Tengoku.ArchonFirstproofResults.FirstProof.FirstProof4.Auxiliary.Residue

/-!
# Translation Invariance, Sign Between Roots, Squarefree Lemmas

This file proves that rPoly commutes with translation, establishes
sign patterns between ordered roots, and proves squarefree criteria
for polynomials with distinct real roots.

## Main theorems

- `rPoly_comp_X_sub_C`: rPoly commutes with translation
- `criticalValue_comp_X_sub_C_at_root`: Critical values are translation-invariant
- `eval_sign_between_ordered_roots`: Sign of monic polynomial between roots
- `criticalValue_pos_with_interlacing`: Critical values are positive under interlacing
- `rPoly_squarefree_of_distinct_real_roots`: rPoly is squarefree for distinct roots
- `extract_ordered_real_roots`: Ordered root extraction from separable polynomial
- `squarefree_comp_X_sub_C`: Squarefree is preserved under translation
-/

open scoped Problem4

open Polynomial BigOperators Nat

noncomputable section

namespace Problem4

variable (n : ℕ) (hn : 2 ≤ n)

/-! ### Sign evaluation and squarefree properties -/

/-- rPoly commutes with translation: rPoly n (p.comp(X - C a)) = (rPoly n p).comp(X - C a).
    This follows from the chain rule for polynomial derivatives:
    (p.comp g)' = p'.comp(g) * g', and (X - C a)' = 1.
@isnad1 id=eq.0h3v.s7.0d563a4fedda from=translated src=- shape=552f2f5e vocab=5837595a
-/
lemma rPoly_comp_X_sub_C (n : ℕ) (p : ℝ[X]) (a : ℝ) :
    rPoly n (p.comp (Polynomial.X - Polynomial.C a)) =
    (rPoly n p).comp (Polynomial.X - Polynomial.C a) := by
  simp only [rPoly]
  rw [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.smul_comp]

/-- criticalValue is translation-invariant at roots:
    criticalValue(f.comp(X - C c), n, μ + c) = criticalValue(f, n, μ)
    when μ is a root of rPoly n f.

    Proof: At a root μ of rPoly n f, the RPoly n evaluations agree:
    (RPoly n (f.comp(X-Cc))).eval(μ+c) = f.eval(μ) = (RPoly n f).eval(μ)
    And the rPoly derivatives agree by the chain rule:
    (rPoly n (f.comp(X-Cc)))'.eval(μ+c) = (rPoly n f)'.eval(μ)
@isnad1 id=eq.1h4v.s6.31b7f7713a41 from=translated src=- shape=4aa38c1a vocab=6268ee4d
-/
lemma criticalValue_comp_X_sub_C_at_root (f : ℝ[X]) (n : ℕ) (c μ : ℝ)
    (hroot : (rPoly n f).IsRoot μ) :
    criticalValue (f.comp (Polynomial.X - Polynomial.C c)) n (μ + c) =
    criticalValue f n μ := by
  unfold criticalValue RPoly
  rw [rPoly_comp_X_sub_C]
  -- Key: composition with X - C c, evaluated at μ + c, gives eval at μ
  have hshift : ∀ (g : ℝ[X]),
      (g.comp (Polynomial.X - Polynomial.C c)).eval (μ + c) = g.eval μ := by
    intro g; rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, show μ + c - c = μ from by ring]
  have hrp0 : (rPoly n f).eval μ = 0 := hroot
  -- Numerator: both sides simplify to -f.eval(μ) (since rPoly n f vanishes at μ)
  have hnum : (f.comp (X - C c) - X * (rPoly n f).comp (X - C c)).eval (μ + c) =
      (f - X * rPoly n f).eval μ := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      hshift f, hshift (rPoly n f), hrp0, mul_zero, sub_zero]
  -- Denominator: chain rule gives (rPoly n f)'.comp(X-Cc) * 1, which evals to (rPoly n f)'.eval(μ)
  have hden : ((rPoly n f).comp (X - C c)).derivative.eval (μ + c) =
      (rPoly n f).derivative.eval μ := by
    rw [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul]
    exact hshift (rPoly n f).derivative
  rw [hnum, hden]

/-- Sign of a monic polynomial between consecutive ordered roots.
    If f is monic of degree n with strictly ordered roots λ₀ < ... < λ_{n-1},
    and x is strictly between λⱼ and λⱼ₊₁, then 0 < (-1)^{n-1-j} * f.eval x.

    Proof sketch (product representation): f(x) = ∏ₖ(x - λₖ) since f is monic
    with n roots and degree n.
    * For k = 0,...,j: x > αⱼ >= αₖ, so (x - αₖ) > 0  (j+1 positive factors)
    * For k = j+1,...,n-1: x < αⱼ₊₁ <= αₖ, so (x - αₖ) < 0  (n-1-j negative factors)
    Product sign = (-1)^{n-1-j}, hence (-1)^{n-1-j} * f(x) > 0.
@isnad1 id=lt.7h5v.s7.241462196ab7 from=translated src=- shape=e8038e3e vocab=3208fcc7
-/
lemma eval_sign_between_ordered_roots (f : ℝ[X])
    (hf_monic : f.Monic) (hf_deg : f.natDegree = n)
    (α : Fin n → ℝ) (hα_strict : StrictMono α)
    (hα_roots : ∀ k, f.IsRoot (α k))
    (x : ℝ) (j : Fin (n - 1))
    (hx_above : α ⟨j, by omega⟩ < x)
    (hx_below : x < α ⟨j + 1, by omega⟩) :
    0 < (-1 : ℝ) ^ ((n : ℕ) - 1 - (j : ℕ)) * f.eval x := by
  -- Step 1: Rewrite f as the nodal polynomial ∏ k, (X - C (α k))
  have hf_nodal := monic_eq_nodal n f α hf_monic hf_deg hα_roots hα_strict.injective
  -- Step 2: Evaluate: f.eval x = ∏ k ∈ Finset.univ, (x - α k)
  have heval : f.eval x = ∏ k : Fin n, (x - α k) := by
    rw [hf_nodal, Lagrange.eval_nodal]
  rw [heval]
  -- Step 3: Split Finset.univ into sle = {k | k.val ≤ j.val} and sgt = {k | j.val < k.val}
  set sle := Finset.univ.filter (fun (k : Fin n) ↦ k.val ≤ j.val) with sle_def
  set sgt := Finset.univ.filter (fun (k : Fin n) ↦ ¬(k.val ≤ j.val)) with sgt_def
  have hunion : Finset.univ = sle ∪ sgt := by
    rw [sle_def, sgt_def, Finset.filter_union_filter_not_eq]
  have hdisj : Disjoint sle sgt := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [sle_def, Finset.mem_filter] at hk1
    simp only [sgt_def, Finset.mem_filter] at hk2
    exact hk2.2 hk1.2
  -- Step 4: Factor out (-1) from sgt
  -- For k ∈ sgt: k.val > j.val, so k.val ≥ j.val + 1, so α k ≥ α ⟨j+1,_⟩ > x
  -- Thus x - α k = -(α k - x)
  have hIoi_prod : ∏ k ∈ sgt, (x - α k) =
      (-1 : ℝ) ^ sgt.card * ∏ k ∈ sgt, (α k - x) := by
    conv_lhs =>
      arg 2; ext k
      rw [show x - α k = -1 * (α k - x) from by ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const, mul_comm]
  -- Step 5: Card of sgt = n - 1 - j.val
  -- sgt = {k ∈ Fin n | k.val > j.val} = {j+1, j+2, ..., n-1}
  have hcard : sgt.card = n - 1 - j.val := by
    have hsgt_eq : sgt = Finset.Ioi ⟨j.val, by omega⟩ := by
      ext k; constructor
      · intro hk; simp only [sgt_def, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rw [Finset.mem_Ioi]; exact Fin.mk_lt_mk.mpr (by omega)
      · intro hk; rw [Finset.mem_Ioi] at hk
        simp only [sgt_def, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Nat.not_le.mpr (Fin.mk_lt_mk.mp hk)
    rw [hsgt_eq, Fin.card_Ioi]
  -- Step 6: Rewrite the product using the decomposition
  rw [hunion, Finset.prod_union hdisj, hIoi_prod, hcard]
  -- Cancel (-1)^e pairs, then show both sub-products are positive.
  set e := n - 1 - j.val with e_def
  set P1 := ∏ k ∈ sle, (x - α k) with P1_def
  set P2 := ∏ k ∈ sgt, (α k - x) with P2_def
  -- Cancel (-1)^e * (-1)^e = 1
  have key : (-1 : ℝ) ^ e * (P1 * ((-1) ^ e * P2)) = P1 * P2 := by
    have h1 : ((-1 : ℝ) ^ e) * ((-1 : ℝ) ^ e) = 1 := by
      rw [← pow_add, ← two_mul]
      exact Even.neg_one_pow ⟨e, by omega⟩
    calc (-1 : ℝ) ^ e * (P1 * ((-1) ^ e * P2))
        = ((-1 : ℝ) ^ e * (-1) ^ e) * (P1 * P2) := by ring
      _ = 1 * (P1 * P2) := by rw [h1]
      _ = P1 * P2 := one_mul _
  rw [key]
  -- Step 7: Show P1 * P2 > 0 (both products are positive)
  apply mul_pos
  · -- ∏ k ∈ sle, (x - α k) > 0: for k ∈ sle, k.val ≤ j.val, so α k ≤ α ⟨j,_⟩ < x
    apply Finset.prod_pos
    intro k hk; simp only [sle_def, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have : α k ≤ α ⟨j.val, by omega⟩ :=
      hα_strict.monotone (Fin.mk_le_mk.mpr hk)
    linarith
  · -- ∏ k ∈ sgt, (α k - x) > 0: for k ∈ sgt, k.val > j.val, so k.val ≥ j+1,
    -- hence α k ≥ α ⟨j+1,_⟩ > x
    apply Finset.prod_pos
    intro k hk; simp only [sgt_def, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hk_ge : k.val ≥ j.val + 1 := by omega
    have : α ⟨j.val + 1, by omega⟩ ≤ α k :=
      hα_strict.monotone (Fin.mk_le_mk.mpr hk_ge)
    linarith

/-- A product of distinct linear factors is squarefree. If `roots` is injective
    (all roots are distinct), then ∏ᵢ (X - C(roots i)) has no repeated factors.
@isnad1 id=squarefr.1h2v.s7.a9441a145b4a from=translated src=- shape=1eef78d8 vocab=8230191a
-/
lemma squarefree_of_prod_distinct_linear (m : ℕ) (roots : Fin m → ℝ)
    (hInj : Function.Injective roots) :
    Squarefree (∏ i : Fin m, (X - C (roots i))) :=
  (separable_prod_X_sub_C_iff.mpr hInj).squarefree

/-- A monic real-rooted polynomial with exactly deg(f) distinct
    roots is squarefree. Proof: f splits over ℝ (from
    real-rootedness), has n distinct roots → Nodup → separable.
@isnad1 id=squarefr.5h3v.s6.19622632f14a from=translated src=- shape=0eca86ac vocab=22072516
-/
lemma squarefree_of_card_roots_eq_deg (f : ℝ[X]) (m : ℕ)
    (hf_monic : f.Monic) (hf_deg : f.natDegree = m)
    (hf_real : ∀ z : ℂ, (f.map (algebraMap ℝ ℂ)).IsRoot z → z.im = 0)
    (roots : Fin m → ℝ) (hroots_strict : StrictMono roots)
    (hroots : ∀ i, f.IsRoot (roots i)) :
    Squarefree f := by
  -- Step 1: f splits over ℝ
  have hfc_splits : (f.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
  have hfc_range : ∀ a ∈ (f.map (algebraMap ℝ ℂ)).roots,
      a ∈ (algebraMap ℝ ℂ).range := by
    intro z hz
    have hne : f.map (algebraMap ℝ ℂ) ≠ 0 :=
      Polynomial.map_ne_zero (Polynomial.Monic.ne_zero hf_monic)
    have him : z.im = 0 := hf_real z ((Polynomial.mem_roots hne).mp hz)
    exact ⟨z.re, Complex.ext (by simp [Complex.ofReal_re])
      (by simp [him, Complex.ofReal_im])⟩
  have hf_splits : f.Splits :=
    hfc_splits.of_splits_map (algebraMap ℝ ℂ) hfc_range
  -- Step 2: f.roots.card = m
  have hcard : f.roots.card = m := by
    rw [← hf_deg]; exact hf_splits.natDegree_eq_card_roots.symm
  -- Step 3: Each roots(i) is in f.roots
  have hmem : ∀ i, roots i ∈ f.roots := by
    intro i
    exact (Polynomial.mem_roots (Polynomial.Monic.ne_zero hf_monic)).mpr (hroots i)
  -- Step 4: f.roots.toFinset contains all m distinct values (pigeonhole)
  have htoFinset_card : m ≤ f.roots.toFinset.card := by
    have hinj : Function.Injective
        (fun i : Fin m ↦
          (⟨roots i, Multiset.mem_toFinset.mpr (hmem i)⟩ :
            f.roots.toFinset)) := by
      intro i j hij
      exact hroots_strict.injective (Subtype.mk_eq_mk.mp hij)
    have h := Fintype.card_le_of_injective _ hinj
    rwa [Fintype.card_fin, Fintype.card_coe] at h
  -- Step 5: Nodup (toFinset.card = card implies Nodup)
  have htf_le : f.roots.toFinset.card ≤ f.roots.card :=
    @Multiset.toFinset_card_le ℝ _ f.roots
  have hnodup : f.roots.Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup]
    exact le_antisymm htf_le (by linarith)
  -- Step 6: Nodup + Splits → Separable → Squarefree
  have hsep : f.Separable :=
    (Polynomial.nodup_roots_iff_of_splits (Polynomial.Monic.ne_zero hf_monic)
      hf_splits).mp hnodup
  exact hsep.squarefree

/-- **Extraction of ordered real roots**: If a monic separable polynomial of degree m
    has all complex roots with zero imaginary part, then it has m distinct ordered real roots.
    Proof: separability gives card(roots) = m, all roots are real, sorting gives strict order.
@isnad1 id=ex.4h2v.s6.2717fa9d24ba from=translated src=- shape=9797e029 vocab=22072516
-/
lemma extract_ordered_real_roots (f : ℝ[X]) (m : ℕ)
    (hf_monic : f.Monic) (hf_deg : f.natDegree = m)
    (hf_real : ∀ z : ℂ, (f.map (algebraMap ℝ ℂ)).IsRoot z → z.im = 0)
    (hf_sep : Squarefree f) :
    ∃ (μ : Fin m → ℝ), StrictMono μ ∧ (∀ i, f.IsRoot (μ i)) := by
  have hf_sep' : f.Separable := PerfectField.separable_iff_squarefree.mpr hf_sep
  have hfc_splits : (f.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
  have hfc_range :
      ∀ a ∈ (f.map (algebraMap ℝ ℂ)).roots,
        a ∈ (algebraMap ℝ ℂ).range := by
    intro z hz
    have hne : f.map (algebraMap ℝ ℂ) ≠ 0 :=
      Polynomial.map_ne_zero (Polynomial.Monic.ne_zero hf_monic)
    have hroot : (f.map (algebraMap ℝ ℂ)).IsRoot z := (Polynomial.mem_roots hne).mp hz
    have him : z.im = 0 := hf_real z hroot
    exact ⟨z.re, Complex.ext (by simp [Complex.ofReal_re]) (by simp [him, Complex.ofReal_im])⟩
  have hf_splits : f.Splits :=
    hfc_splits.of_splits_map (algebraMap ℝ ℂ) hfc_range
  have hcard : f.roots.card = m := by
    rw [← hf_deg]; exact hf_splits.natDegree_eq_card_roots.symm
  have hnodup : f.roots.Nodup := Polynomial.nodup_roots hf_sep'
  set L := f.roots.sort (· ≤ ·) with hL_def
  have hL_length : L.length = m := by rw [Multiset.length_sort, hcard]
  have hL_sorted_le : L.SortedLE := (Multiset.pairwise_sort f.roots (· ≤ ·)).sortedLE
  have hL_nodup : L.Nodup := by
    rw [← Multiset.coe_nodup, Multiset.sort_eq]; exact hnodup
  have hL_sorted_lt : L.SortedLT := hL_sorted_le.sortedLT_of_nodup hL_nodup
  have hL_strictMono : StrictMono L.get := hL_sorted_lt.strictMono_get
  refine ⟨fun i ↦ L.get (i.cast hL_length.symm), ?_, ?_⟩
  · intro i j hij; exact hL_strictMono (by simpa using hij)
  · intro i
    have hmem : L.get (i.cast hL_length.symm) ∈ L := List.get_mem L _
    have hmem' : L.get (i.cast hL_length.symm) ∈ f.roots := by
      rwa [← Multiset.mem_sort (r := (· ≤ ·))]
    rwa [Polynomial.mem_roots (Polynomial.Monic.ne_zero hf_monic)] at hmem'

/-- Squarefree is preserved under composition with (X - C a).
    If p is squarefree, then p.comp(X - C a) is squarefree.
    Proof: if d² ∣ p.comp(X-Ca), compose with (X+Ca) to get (d.comp(X+Ca))² ∣ p,
    hence d.comp(X+Ca) is a unit, hence d is a unit.
@isnad1 id=squarefr.1h2v.s6.60a3095bbadc from=translated src=- shape=f25d2c45 vocab=35a99bbe
-/
lemma squarefree_comp_X_sub_C (p : ℝ[X]) (a : ℝ) (hp : Squarefree p) :
    Squarefree (p.comp (X - C a)) := by
  rw [Squarefree] at hp ⊢
  intro d hd
  -- hd : d * d ∣ p.comp(X - C a)
  -- Compose both sides with (X + C a) to recover p
  have hcomp_inv : (X - C a).comp (X + C a) = (X : ℝ[X]) := by
    simp [sub_comp, X_comp, C_comp]
  have hcomp_id : (p.comp (X - C a)).comp (X + C a) = p := by
    rw [Polynomial.comp_assoc, hcomp_inv, Polynomial.comp_X]
  -- d.comp(X+Ca) * d.comp(X+Ca) ∣ p
  have hd' : d.comp (X + C a) * d.comp (X + C a) ∣ p := by
    rw [← hcomp_id]
    obtain ⟨e, he⟩ := hd
    exact ⟨e.comp (X + C a), by rw [he]; simp [Polynomial.mul_comp, mul_assoc]⟩
  -- So d.comp(X+Ca) is a unit
  have hunit := hp _ hd'
  -- A unit polynomial is a nonzero constant c. d.comp(X+Ca) = C c with isUnit c.
  -- Composing with (X - C a): d = (C c).comp(X - C a) = C c, which is a unit.
  rw [Polynomial.isUnit_iff] at hunit ⊢
  obtain ⟨c, hc_ne, hc_eq⟩ := hunit
  refine ⟨c, hc_ne, ?_⟩
  -- d = d.comp(X).comp(X) but we need d from d.comp(X+Ca) = C c
  -- d.comp(X+Ca) = C c, so d = (C c).comp(X-Ca) = C c
  have hcomp_inv2 : (X + C a).comp (X - C a) = (X : ℝ[X]) := by
    simp [add_comp, X_comp, C_comp, sub_add_cancel]
  have hd_eq : d = (d.comp (X + C a)).comp (X - C a) := by
    rw [Polynomial.comp_assoc, hcomp_inv2, Polynomial.comp_X]
  rw [hd_eq, hc_eq.symm, Polynomial.C_comp]

end Problem4

end
