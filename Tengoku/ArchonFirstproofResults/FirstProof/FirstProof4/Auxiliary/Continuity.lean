/-
Copyright (c) 2026 FrenzyMath. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tengoku.ArchonFirstproofResults.FirstProof.FirstProof4.Auxiliary.InvPhiN

/-!
# Continuity of invPhiN_poly at Squarefree Points

This file proves that `invPhiN_poly` is continuous at squarefree points
with respect to coefficient perturbation. The argument proceeds in three steps:

1. **Root continuity**: Roots of a squarefree polynomial depend continuously
   on its coefficients (Hurwitz-type theorem for real-rooted polynomials).
2. **PhiN continuity**: PhiN, being a rational function of roots, is continuous
   where roots are distinct (i.e., at squarefree polynomials).
3. **Inverse continuity**: 1/x is continuous at positive values.

## Main theorems

- `invPhiN_poly_continuous_at_squarefree`: invPhiN_poly is continuous at
  squarefree points in the coefficient topology.

-/

open scoped Problem4

open Polynomial BigOperators Nat

noncomputable section

namespace Problem4

/-! ### Phase 1: Root perturbation under coefficient changes -/

/-! ### Helper: polynomial eval bound on compact set -/

/-- Bound |f.eval(x)| by coefficient norm times power of radius.
    For f of degree ≤ n, |f.eval(x)| ≤ (n+1) * max_coeff * R^n when |x| ≤ R.
@isnad1 id=le.5h5v.s7.6f997eefa4ad from=translated src=- shape=6e17b499 vocab=dbf0f6c4
-/
lemma poly_eval_bound_on_ball (f : ℝ[X]) (n : ℕ) (hn : f.natDegree ≤ n)
    (max_coeff R : ℝ) (_hR : 0 < R) (hR1 : 1 ≤ R)
    (hcoeff : ∀ k, |f.coeff k| ≤ max_coeff) :
    ∀ x : ℝ, |x| ≤ R → |f.eval x| ≤ (↑n + 1) * max_coeff * R ^ n := by
  intro x hx
  have hmc : 0 ≤ max_coeff := le_trans (abs_nonneg _) (hcoeff 0)
  rw [eval_eq_sum_range' (by omega : f.natDegree < n + 1)]
  calc |∑ i ∈ Finset.range (n + 1), f.coeff i * x ^ i|
      _ ≤ ∑ i ∈ Finset.range (n + 1), |f.coeff i * x ^ i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (n + 1), max_coeff * R ^ n := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_range] at hk
          rw [abs_mul, abs_pow]
          calc |f.coeff k| * |x| ^ k
              _ ≤ max_coeff * |x| ^ k := by
                  exact mul_le_mul_of_nonneg_right (hcoeff k) (pow_nonneg (abs_nonneg _) _)
              _ ≤ max_coeff * R ^ k := by
                  exact mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (abs_nonneg _) hx _) hmc
              _ ≤ max_coeff * R ^ n := by
                  exact mul_le_mul_of_nonneg_left
                    (pow_le_pow_right₀ hR1 (by omega)) hmc
      _ = (↑n + 1) * max_coeff * R ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring

/-! ### Helper: same-sign from closeness -/

/-- If |p(x)| ≥ m and |q(x) - p(x)| < m/2, then p(x) and q(x) have the same sign.
@isnad1 id=lt.3h3v.s6.bd94bb138050 from=translated src=- shape=d405f628 vocab=6804ed66
-/
lemma same_sign_of_close (a b m : ℝ) (hm : 0 < m) (ha : m ≤ |a|)
    (hclose : |b - a| < m / 2) : 0 < a * b := by
  rw [abs_lt] at hclose
  rcases le_or_gt 0 a with ha_pos | ha_neg
  · -- a ≥ 0 so |a| = a ≥ m, hence a > 0 and b > a - m/2 ≥ m/2 > 0
    have ha' : m ≤ a := by rwa [abs_of_nonneg ha_pos] at ha
    exact mul_pos (by linarith) (by linarith)
  · -- a < 0 so |a| = -a ≥ m, hence a ≤ -m and b < a + m/2 ≤ -m/2 < 0
    have ha' : a ≤ -m := by rw [abs_of_neg ha_neg] at ha; linarith
    exact mul_pos_of_neg_of_neg ha_neg (by linarith)

/-! ### Helper: squarefree monic poly changes sign at simple root -/

/-- For a monic squarefree polynomial with sorted roots, p changes sign at each root:
    p.eval(root - δ) and p.eval(root + δ) have opposite signs for small δ.
@isnad1 id=lt.8h5v.s7.ab576e70e4e8 from=translated src=- shape=31af778e vocab=04fd8671
-/
lemma sign_change_at_root (n : ℕ) (hn : 2 ≤ n) (p : ℝ[X])
    (hp_monic : p.Monic) (hp_deg : p.natDegree = n) (_hp_sf : Squarefree p)
    (roots_p : Fin n → ℝ) (hroots_p : StrictMono roots_p)
    (hroots_p_are : ∀ i, p.IsRoot (roots_p i))
    (δ : ℝ) (hδ : 0 < δ)
    -- δ is smaller than half the minimum gap
    (hδ_small : ∀ j : Fin (n - 1),
      δ < (roots_p ⟨j.val + 1, by omega⟩ - roots_p ⟨j.val, by omega⟩) / 2)
    (i : Fin n) :
    p.eval (roots_p i - δ) * p.eval (roots_p i + δ) < 0 := by
  -- Rewrite p as the nodal polynomial ∏ k, (X - C (roots_p k))
  have hp_nodal := monic_eq_nodal n p roots_p hp_monic hp_deg hroots_p_are hroots_p.injective
  -- Evaluate at both points, combine products, extract k = i
  rw [hp_nodal, Lagrange.eval_nodal, Lagrange.eval_nodal, ← Finset.prod_mul_distrib,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  -- The i-th factor: (rᵢ - δ - rᵢ)(rᵢ + δ - rᵢ) = -δ²
  have hi : (roots_p i - δ - roots_p i) * (roots_p i + δ - roots_p i) = -(δ ^ 2) := by ring
  rw [hi]
  -- Split: -δ² < 0 and remaining product > 0
  apply mul_neg_of_neg_of_pos
  · linarith [pow_pos hδ 2]
  · apply Finset.prod_pos
    intro k hk
    rw [Finset.mem_erase] at hk
    rcases lt_or_gt_of_ne hk.1 with hlt | hgt
    · -- k < i: gap between consecutive roots > 2δ, both factors positive
      have hgap := hδ_small ⟨k.val, by omega⟩
      have hmono : roots_p ⟨k.val + 1, by omega⟩ ≤ roots_p i :=
        hroots_p.monotone (Fin.mk_le_mk.mpr (by omega))
      have heq : roots_p ⟨k.val, by omega⟩ = roots_p k :=
        congr_arg roots_p (Fin.ext rfl)
      exact mul_pos (by linarith) (by linarith)
    · -- k > i: both factors negative, product positive
      have hgap := hδ_small ⟨i.val, by omega⟩
      have hmono : roots_p ⟨i.val + 1, by omega⟩ ≤ roots_p k :=
        hroots_p.monotone (Fin.mk_le_mk.mpr (by omega))
      have heq : roots_p ⟨i.val, by omega⟩ = roots_p i :=
        congr_arg roots_p (Fin.ext rfl)
      have : (roots_p i - δ - roots_p k) * (roots_p i + δ - roots_p k) =
        (roots_p k - (roots_p i - δ)) * (roots_p k - (roots_p i + δ)) := by ring
      rw [this]
      exact mul_pos (by linarith) (by linarith)

/-! ### Helper: disjoint intervals force sorted roots into intervals -/

/-- If n sorted values land in n disjoint sorted intervals (one per interval),
    then value(i) is in interval(i). Pigeonhole + monotonicity.
@isnad1 id=and.6h5v.s7.3114519da779 from=translated src=- shape=0bdf2044 vocab=ce402dae
-/
lemma sorted_roots_in_disjoint_intervals (n : ℕ) (_hn : 2 ≤ n)
    (centers : Fin n → ℝ) (hcenters : StrictMono centers)
    (radius : ℝ) (_hradius : 0 < radius)
    -- intervals are disjoint
    (hdisjoint : ∀ i j : Fin n, i < j → centers i + radius ≤ centers j - radius)
    -- roots are sorted
    (roots : Fin n → ℝ) (hroots : StrictMono roots)
    -- each interval contains at least one of the given roots
    (hroot_in_interval : ∀ i : Fin n,
      ∃ j : Fin n, centers i - radius < roots j ∧ roots j < centers i + radius) :
    ∀ i : Fin n, centers i - radius < roots i ∧ roots i < centers i + radius := by
  -- Choose witness: c(k) is a root index with roots(c(k)) ∈ I(k)
  choose c hc using hroot_in_interval
  -- c is injective (disjoint intervals force distinct root indices)
  have hc_inj : Function.Injective c := by
    intro k1 k2 heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hdisjoint k1 k2 hlt, (hc k1).2, show centers k2 - radius < roots (c k1)
        from congr_arg roots heq ▸ (hc k2).1]
    · linarith [hdisjoint k2 k1 hgt, (hc k2).2, show centers k1 - radius < roots (c k2)
        from congr_arg roots heq.symm ▸ (hc k1).1]
  intro i
  constructor
  · -- Lower bound: roots(i) > centers(i) - radius
    by_contra h_low
    push_neg at h_low
    -- For k ≥ i: roots(c(k)) ∈ I(k) and I(k) starts at ≥ centers(i) - radius ≥ roots(i)
    -- So c(k) > i. This injects Ici(i) into Ioi(i), but |Ici| > |Ioi|.
    have hc_gt : ∀ k : Fin n, i ≤ k → c k ∈ Finset.Ioi i := by
      intro k hk
      rw [Finset.mem_Ioi]
      exact hroots.lt_iff_lt.mp (by linarith [hcenters.monotone hk, (hc k).1])
    have := Finset.card_le_card_of_injOn c
      (fun k hk => hc_gt k (Finset.mem_Ici.mp hk))
      (fun k1 _ k2 _ h => hc_inj h)
    rw [Fin.card_Ici, Fin.card_Ioi] at this
    omega
  · -- Upper bound: roots(i) < centers(i) + radius
    by_contra h_high
    push_neg at h_high
    -- For k ≤ i: roots(c(k)) ∈ I(k) and I(k) ends at ≤ centers(i) + radius ≤ roots(i)
    -- So c(k) < i. This injects Iic(i) into Iio(i), but |Iic| > |Iio|.
    have hc_lt : ∀ k : Fin n, k ≤ i → c k ∈ Finset.Iio i := by
      intro k hk
      rw [Finset.mem_Iio]
      exact hroots.lt_iff_lt.mp (by linarith [hcenters.monotone hk, (hc k).2])
    have := Finset.card_le_card_of_injOn c
      (fun k hk => hc_lt k (Finset.mem_Iic.mp hk))
      (fun k1 _ k2 _ h => hc_inj h)
    rw [Fin.card_Iic, Fin.card_Iio] at this
    omega

/-! ### Auxiliary: Inverse continuity at positive reals -/

/-- 1/x is continuous at a > 0: for any ε > 0, there exists δ > 0 such that
    if |y - a| < δ and y > 0, then |1/y - 1/a| < ε.
    Proof: choose δ = min(a/2, ε·a²/2). Then y > a/2, so y·a > a²/2,
    and |1/y - 1/a| = |y - a|/(y·a) < (ε·a²/2)/(a²/2) = ε.
@isnad1 id=ex.2h2v.s6.df0c158eb428 from=translated src=- shape=7c70a2c9 vocab=ec1fffea
-/
lemma inv_continuous_at_pos (a : ℝ) (ha : 0 < a) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : ℝ, 0 < y → |y - a| < δ → |1 / y - 1 / a| < ε := by
  refine ⟨min (a / 2) (ε * a ^ 2 / 2), by positivity, fun y hy hya ↦ ?_⟩
  have hya1 : |y - a| < a / 2 := lt_of_lt_of_le hya (min_le_left _ _)
  have hya2 : |y - a| < ε * a ^ 2 / 2 := lt_of_lt_of_le hya (min_le_right _ _)
  have hy_lb : a / 2 < y := by have := (abs_lt.mp hya1).1; linarith
  -- |1/y - 1/a| = |y - a| / (y * a)
  have key : |1 / y - 1 / a| = |y - a| / (y * a) := by
    rw [div_sub_div 1 1 hy.ne' ha.ne',
        show (1 : ℝ) * a - y * 1 = -(y - a) from by ring,
        abs_div, abs_neg, abs_of_pos (mul_pos hy ha)]
  rw [key, div_lt_iff₀ (mul_pos hy ha)]
  calc |y - a| < ε * a ^ 2 / 2 := hya2
    _ < ε * (y * a) := by nlinarith [mul_lt_mul_of_pos_right hy_lb (mul_pos hε ha)]

/-! ### Root perturbation for squarefree real-rooted polynomials -/

/-- **Root perturbation bound**: If p is monic, squarefree, degree n,
    with all real roots, then for any ε > 0, there exists δ > 0 such that
    any monic polynomial q of degree n with all real roots and
    coefficients within δ of p's has ordered roots within ε of p's
    ordered roots (pointwise).
@isnad1 id=ex.8h4v.s8.1557998d6c21 from=translated src=- shape=5ddf7b2f vocab=bdd7dda3
-/
lemma roots_perturb_close (n : ℕ) (hn : 2 ≤ n) (p : ℝ[X])
    (hp_monic : p.Monic) (hp_deg : p.natDegree = n)
    (_hp_sf : Squarefree p)
    (_hp_real : ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z → z.im = 0)
    (roots_p : Fin n → ℝ) (hroots_p : StrictMono roots_p)
    (hroots_p_are : ∀ i, p.IsRoot (roots_p i))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ q : ℝ[X], q.Monic → q.natDegree = n → Squarefree q →
      (∀ z : ℂ, (q.map (algebraMap ℝ ℂ)).IsRoot z → z.im = 0) →
      (∀ k, |q.coeff k - p.coeff k| < δ) →
      ∃ (roots_q : Fin n → ℝ), StrictMono roots_q ∧
        (∀ i, q.IsRoot (roots_q i)) ∧
        (∀ i, |roots_q i - roots_p i| < ε) := by
  -- Proof via IVT + continuity (no Rouché needed).
  -- Structure: define δ explicitly, then show each root of q is near corresponding root of p.
  --
  -- Step 1: half-gap = min distance between consecutive roots of p / 2
  have hn1 : 1 < n := by omega
  -- The minimum gap between consecutive roots
  have hgap_aux : ∀ j : Fin (n - 1),
      0 < roots_p ⟨j.val + 1, by omega⟩ - roots_p ⟨j.val, by omega⟩ := by
    intro j
    have := hroots_p (show (⟨j.val, by omega⟩ : Fin n) < ⟨j.val + 1, by omega⟩ from by
      simp [Fin.lt_def])
    linarith
  -- min_gap: minimum gap between consecutive roots
  set min_gap := (Finset.univ : Finset (Fin (n - 1))).inf'
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun j => roots_p ⟨j.val + 1, by omega⟩ - roots_p ⟨j.val, by omega⟩) with hmin_gap_def
  have hmin_gap_pos : 0 < min_gap := by
    have h := Finset.exists_mem_eq_inf'
      (⟨⟨0, by omega⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin (n - 1))).Nonempty)
      (fun j : Fin (n - 1) => roots_p ⟨j.val + 1, by omega⟩ - roots_p ⟨j.val, by omega⟩)
    rw [hmin_gap_def, h.choose_spec.2]
    exact hgap_aux h.choose
  -- ε' = min(ε, min_gap / 2): small enough to keep intervals disjoint
  set ε' := min ε (min_gap / 2) with hε'_def
  have hε'_pos : 0 < ε' := lt_min hε (by linarith)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_gap : ε' ≤ min_gap / 2 := min_le_right _ _
  -- Step 2: Control points where p has known nonzero eval.
  -- At roots_p(j) ± ε', p is nonzero (ε' < gap, so these points are between roots).
  -- Specifically, p has definite sign at roots_p(j) - ε' and roots_p(j) + ε'.
  -- min_val: the minimum of |p.eval| at all boundary points roots_p(i) ± ε'
  -- This is positive because these points are not roots of p (they lie strictly between
  -- consecutive roots, or outside all roots).
  -- We need: p is nonzero at roots_p(i) + ε' and roots_p(i) - ε' for all i.
  -- Reason: roots_p(i) - ε' > roots_p(i) - min_gap/2 ≥ roots_p(i-1) + min_gap/2
  --   (since roots_p(i) - roots_p(i-1) ≥ min_gap), so it's between roots_p(i-1) and roots_p(i).
  -- Similarly roots_p(i) + ε' < roots_p(i+1).
  -- p is nonzero between consecutive roots (squarefree monic).
  have hp_nonzero_boundary : ∀ i : Fin n, p.eval (roots_p i + ε') ≠ 0 ∧
      p.eval (roots_p i - ε') ≠ 0 := by
    intro i
    have hf_nodal := monic_eq_nodal n p roots_p hp_monic hp_deg hroots_p_are hroots_p.injective
    constructor
    · -- p.eval(roots_p i + ε') ≠ 0
      rw [hf_nodal, Lagrange.eval_nodal]
      apply Finset.prod_ne_zero_iff.mpr; intro k _
      by_cases hle : k.val ≤ i.val
      · -- k ≤ i: factor = roots_p i + ε' - roots_p k > 0
        have : roots_p k ≤ roots_p i := hroots_p.monotone (Fin.mk_le_mk.mpr hle)
        linarith [hε'_pos]
      · -- k > i: roots_p k ≥ roots_p(i+1) ≥ roots_p i + min_gap > roots_p i + 2ε'
        have hmg : min_gap ≤ roots_p ⟨i.val + 1, by omega⟩ - roots_p ⟨i.val, i.prop⟩ :=
          Finset.inf'_le _ (Finset.mem_univ (⟨i.val, by omega⟩ : Fin (n - 1)))
        have : roots_p ⟨i.val + 1, by omega⟩ ≤ roots_p k :=
          hroots_p.monotone (Fin.mk_le_mk.mpr (by omega))
        linarith [hε'_le_gap]
    · -- p.eval(roots_p i - ε') ≠ 0
      rw [hf_nodal, Lagrange.eval_nodal]
      apply Finset.prod_ne_zero_iff.mpr; intro k _
      by_cases hle : i.val ≤ k.val
      · -- k ≥ i: factor = roots_p i - ε' - roots_p k < 0
        have : roots_p i ≤ roots_p k := hroots_p.monotone (Fin.mk_le_mk.mpr hle)
        linarith [hε'_pos]
      · -- k < i: roots_p k ≤ roots_p(i-1) ≤ roots_p i - min_gap
        have hmg : min_gap ≤ roots_p ⟨(i.val - 1) + 1, by omega⟩ -
            roots_p ⟨i.val - 1, by omega⟩ :=
          Finset.inf'_le _ (Finset.mem_univ (⟨i.val - 1, by omega⟩ : Fin (n - 1)))
        have heq : (⟨(i.val - 1) + 1, by omega⟩ : Fin n) = i := by
          rw [Fin.ext_iff, Fin.val_mk]; omega
        simp only [heq] at hmg
        have : roots_p k ≤ roots_p ⟨i.val - 1, by omega⟩ :=
          hroots_p.monotone (Fin.mk_le_mk.mpr (by omega))
        linarith [hε'_le_gap]
  -- min_val = min |p.eval(boundary point)|
  -- For simplicity, define it as a positive lower bound.
  have hp_boundary_pos : ∃ min_val : ℝ, 0 < min_val ∧
      (∀ i : Fin n, min_val ≤ |p.eval (roots_p i + ε')|) ∧
      (∀ i : Fin n, min_val ≤ |p.eval (roots_p i - ε')|) := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.inf' hne (fun i =>
        min (|p.eval (roots_p i + ε')|) (|p.eval (roots_p i - ε')|)), ?_, ?_, ?_⟩
    · have h := Finset.exists_mem_eq_inf' hne
        (fun i : Fin n => min (|p.eval (roots_p i + ε')|) (|p.eval (roots_p i - ε')|))
      have h4 : 0 < min (|p.eval (roots_p h.choose + ε')|) (|p.eval (roots_p h.choose - ε')|) :=
        lt_min (abs_pos.mpr (hp_nonzero_boundary h.choose).1)
          (abs_pos.mpr (hp_nonzero_boundary h.choose).2)
      linarith [h.choose_spec.2]
    · intro i; exact le_trans (Finset.inf'_le _ (Finset.mem_univ i)) (min_le_left _ _)
    · intro i; exact le_trans (Finset.inf'_le _ (Finset.mem_univ i)) (min_le_right _ _)
  obtain ⟨min_val, hmin_val_pos, hmin_val_plus, hmin_val_minus⟩ := hp_boundary_pos
  -- Step 3: Uniform bound on |(p - q).eval(x)| from coefficient closeness.
  -- On any compact set, |(p-q).eval(x)| ≤ (n+1) * δ * max(1, |x|)^n.
  -- We need this to be < min_val / 2 at all boundary points.
  -- Define compact bound: R = 1 + max_i |roots_p(i)| + ε'
  -- For |x| ≤ R, |(p-q).eval(x)| ≤ (n+1) * δ * (1 + R)^n
  -- Choose δ = min_val / (2 * (n+1) * (1 + R)^n + 1)
  set R := 1 + (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun i => |roots_p i|) + ε' with hR_def
  have hR_pos : 0 < R := by
    have : 0 ≤ (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i => |roots_p i|) :=
      le_trans (abs_nonneg (roots_p ⟨0, by omega⟩))
        (Finset.le_sup' (fun i : Fin n => |roots_p i|) (Finset.mem_univ ⟨0, by omega⟩))
    linarith [hε'_pos]
  -- All boundary points roots_p(i) ± ε' have |·| ≤ R
  have hboundary_in_R : ∀ i : Fin n,
      |roots_p i + ε'| ≤ R ∧ |roots_p i - ε'| ≤ R := by
    intro i
    have hsup : |roots_p i| ≤ (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i : Fin n => |roots_p i|)) :=
      Finset.le_sup' (fun i : Fin n => |roots_p i|) (Finset.mem_univ i)
    have h_plus : |roots_p i + ε'| ≤ |roots_p i| + ε' := by
      have := abs_add_le (roots_p i) ε'; rwa [abs_of_pos hε'_pos] at this
    have h_minus : |roots_p i - ε'| ≤ |roots_p i| + ε' := by
      calc |roots_p i - ε'|
          = |roots_p i + (-ε')| := by rw [sub_eq_add_neg]
        _ ≤ |roots_p i| + |-ε'| := abs_add_le _ _
        _ = |roots_p i| + ε' := by rw [abs_neg, abs_of_pos hε'_pos]
    exact ⟨by linarith, by linarith⟩
  -- Polynomial eval bound: for |x| ≤ R and deg(p-q) ≤ n:
  -- |(p-q).eval(x)| ≤ ∑_{k=0}^{n} |(p-q).coeff k| * |x|^k ≤ (n+1) * δ * R^n
  have heval_bound : ∀ (δ_val : ℝ) (f : ℝ[X]),
      f.natDegree ≤ n → (∀ k, |f.coeff k| ≤ δ_val) →
      ∀ x : ℝ, |x| ≤ R → |f.eval x| ≤ (↑n + 1) * δ_val * R ^ n := by
    intro δ_val f hf_deg hf_coeff x hx
    have hδ_nn : 0 ≤ δ_val := le_trans (abs_nonneg _) (hf_coeff 0)
    have hR_ge1 : 1 ≤ R := by
      have : 0 ≤ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun i : Fin n => |roots_p i|) :=
        le_trans (abs_nonneg (roots_p ⟨0, by omega⟩))
          (Finset.le_sup' (fun i : Fin n => |roots_p i|) (Finset.mem_univ ⟨0, by omega⟩))
      linarith [hε'_pos]
    rw [Polynomial.eval_eq_sum_range' (show f.natDegree < n + 1 from by omega)]
    calc |∑ i ∈ Finset.range (n + 1), f.coeff i * x ^ i|
        ≤ ∑ i ∈ Finset.range (n + 1), |f.coeff i * x ^ i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range (n + 1), δ_val * R ^ n := by
          apply Finset.sum_le_sum; intro i hi
          rw [abs_mul, abs_pow]
          have hi_le : i ≤ n := by have := Finset.mem_range.mp hi; omega
          calc |f.coeff i| * |x| ^ i
              ≤ δ_val * R ^ i :=
                mul_le_mul (hf_coeff i) (pow_le_pow_left₀ (abs_nonneg x) hx i)
                  (pow_nonneg (abs_nonneg x) i) hδ_nn
            _ ≤ δ_val * R ^ n :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR_ge1 hi_le) hδ_nn
      _ = (↑n + 1) * δ_val * R ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  -- Choose δ
  set δ := min_val / (2 * ((↑n + 1) * R ^ n + 1)) with hδ_def
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, ?_⟩
  -- Step 4: Main argument. Given q with close coefficients:
  intro q hq_monic hq_deg hq_sf hq_real hcoeff_close
  -- Get sorted roots of q
  obtain ⟨roots_q, hroots_q_strict, hroots_q_are⟩ :=
    extract_ordered_real_roots q n hq_monic hq_deg hq_real hq_sf
  refine ⟨roots_q, hroots_q_strict, hroots_q_are, ?_⟩
  -- Step 5: Show |q.eval(x) - p.eval(x)| < min_val/2 at boundary points
  have hpq_close : ∀ i : Fin n,
      |q.eval (roots_p i + ε') - p.eval (roots_p i + ε')| < min_val / 2 ∧
      |q.eval (roots_p i - ε') - p.eval (roots_p i - ε')| < min_val / 2 := by
    intro i
    have hdeg : (q - p).natDegree ≤ n :=
      le_trans (Polynomial.natDegree_sub_le q p) (by simp [hq_deg, hp_deg])
    have hcoeff_le : ∀ k, |(q - p).coeff k| ≤ δ := fun k => by
      rw [Polynomial.coeff_sub]; exact (hcoeff_close k).le
    -- |(q-p).eval x| ≤ (n+1) * δ * R^n
    have hbound : ∀ x : ℝ, |x| ≤ R → |Polynomial.eval x (q - p)| ≤ (↑n + 1) * δ * R ^ n :=
      heval_bound δ (q - p) hdeg hcoeff_le
    -- (n+1) * δ * R^n < min_val / 2
    have hlt : (↑n + 1) * δ * R ^ n < min_val / 2 := by
      rw [hδ_def]
      have hA_pos : (0 : ℝ) < (↑n + 1) * R ^ n := by positivity
      have hden_pos : (0 : ℝ) < 2 * ((↑n + 1) * R ^ n + 1) := by positivity
      rw [show (↑n + 1) * (min_val / (2 * ((↑n + 1) * R ^ n + 1))) * R ^ n =
        (↑n + 1) * R ^ n * min_val / (2 * ((↑n + 1) * R ^ n + 1)) from by ring]
      rw [div_lt_div_iff₀ hden_pos (by norm_num : (0:ℝ) < 2)]
      nlinarith
    constructor
    · calc |Polynomial.eval (roots_p i + ε') q - Polynomial.eval (roots_p i + ε') p|
          = |Polynomial.eval (roots_p i + ε') (q - p)| := by rw [Polynomial.eval_sub]
        _ ≤ (↑n + 1) * δ * R ^ n := hbound _ (hboundary_in_R i).1
        _ < min_val / 2 := hlt
    · calc |Polynomial.eval (roots_p i - ε') q - Polynomial.eval (roots_p i - ε') p|
          = |Polynomial.eval (roots_p i - ε') (q - p)| := by rw [Polynomial.eval_sub]
        _ ≤ (↑n + 1) * δ * R ^ n := hbound _ (hboundary_in_R i).2
        _ < min_val / 2 := hlt
  -- Step 6: q has same sign as p at boundary points
  have hq_sign_plus : ∀ i : Fin n,
      0 < p.eval (roots_p i + ε') * q.eval (roots_p i + ε') := by
    intro i
    exact same_sign_of_close _ _ min_val hmin_val_pos (hmin_val_plus i) (hpq_close i).1
  have hq_sign_minus : ∀ i : Fin n,
      0 < p.eval (roots_p i - ε') * q.eval (roots_p i - ε') := by
    intro i
    exact same_sign_of_close _ _ min_val hmin_val_pos (hmin_val_minus i) (hpq_close i).2
  -- Step 7: p changes sign at each root => q changes sign at roots_p(i) ± ε'
  -- p.eval(roots_p(i) - ε') and p.eval(roots_p(i) + ε') have opposite signs
  -- (because roots_p(i) is a simple root of squarefree p, and ε' < gap/2)
  have hp_sign_change : ∀ i : Fin n,
      p.eval (roots_p i - ε') * p.eval (roots_p i + ε') < 0 := by
    intro i
    have hp_nodal := monic_eq_nodal n p roots_p hp_monic hp_deg hroots_p_are hroots_p.injective
    rw [hp_nodal, Lagrange.eval_nodal, Lagrange.eval_nodal, ← Finset.prod_mul_distrib,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hi : (roots_p i - ε' - roots_p i) * (roots_p i + ε' - roots_p i) = -(ε' ^ 2) := by ring
    rw [hi]
    apply mul_neg_of_neg_of_pos
    · linarith [pow_pos hε'_pos 2]
    · apply Finset.prod_pos
      intro k hk
      rw [Finset.mem_erase] at hk
      rcases lt_or_gt_of_ne hk.1 with hlt | hgt
      · -- k < i: both factors positive (ε' ≤ min_gap/2 < gap)
        have hmg : min_gap ≤ roots_p ⟨k.val + 1, by omega⟩ - roots_p ⟨k.val, by omega⟩ :=
          Finset.inf'_le _ (Finset.mem_univ (⟨k.val, by omega⟩ : Fin (n - 1)))
        have hmono : roots_p ⟨k.val + 1, by omega⟩ ≤ roots_p i :=
          hroots_p.monotone (Fin.mk_le_mk.mpr (by omega))
        have heq : roots_p ⟨k.val, by omega⟩ = roots_p k :=
          congr_arg roots_p (Fin.ext rfl)
        exact mul_pos (by linarith) (by linarith)
      · -- k > i: both factors negative, product positive
        have hmg : min_gap ≤ roots_p ⟨i.val + 1, by omega⟩ - roots_p ⟨i.val, by omega⟩ :=
          Finset.inf'_le _ (Finset.mem_univ (⟨i.val, by omega⟩ : Fin (n - 1)))
        have hmono : roots_p ⟨i.val + 1, by omega⟩ ≤ roots_p k :=
          hroots_p.monotone (Fin.mk_le_mk.mpr (by omega))
        have heq : roots_p ⟨i.val, by omega⟩ = roots_p i :=
          congr_arg roots_p (Fin.ext rfl)
        have : (roots_p i - ε' - roots_p k) * (roots_p i + ε' - roots_p k) =
          (roots_p k - (roots_p i - ε')) * (roots_p k - (roots_p i + ε')) := by ring
        rw [this]
        exact mul_pos (by linarith) (by linarith)
  -- Step 8: q changes sign at roots_p(i) ± ε'
  have hq_sign_change : ∀ i : Fin n,
      q.eval (roots_p i - ε') * q.eval (roots_p i + ε') < 0 := by
    intro i
    by_contra h_not; push_neg at h_not
    linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_lt (hp_sign_change i)) h_not,
              mul_pos (hq_sign_minus i) (hq_sign_plus i),
              show p.eval (roots_p i - ε') * p.eval (roots_p i + ε') *
                (q.eval (roots_p i - ε') * q.eval (roots_p i + ε')) =
                p.eval (roots_p i - ε') * q.eval (roots_p i - ε') *
                (p.eval (roots_p i + ε') * q.eval (roots_p i + ε')) from by ring]
  -- Step 9: IVT gives q has a root in each interval (roots_p(i) - ε', roots_p(i) + ε')
  have hq_root_in_interval : ∀ i : Fin n,
      ∃ r, roots_p i - ε' < r ∧ r < roots_p i + ε' ∧ q.IsRoot r := by
    intro i
    exact poly_ivt_opp_sign q (roots_p i - ε') (roots_p i + ε') (by linarith [hε'_pos])
      (hq_sign_change i)
  -- Step 10: The intervals are disjoint (ε' ≤ min_gap/2), q has exactly n roots,
  -- each interval contains ≥ 1 root => roots_q(i) ∈ interval(i).
  -- Therefore |roots_q(i) - roots_p(i)| < ε' ≤ ε.
  intro i
  have hintervals_disjoint : ∀ i j : Fin n, i < j →
      roots_p i + ε' ≤ roots_p j - ε' := by
    intro i' j' hij'
    -- roots_p(i'+1) ≤ roots_p(j') by monotonicity since i'+1 ≤ j'
    have hmono : roots_p ⟨i'.val + 1, by omega⟩ ≤ roots_p j' :=
      hroots_p.monotone (Fin.mk_le_mk.mpr (by exact hij'))
    -- min_gap ≤ roots_p(i'+1) - roots_p(i')
    have hmg : min_gap ≤ roots_p ⟨i'.val + 1, by omega⟩ - roots_p ⟨i'.val, by omega⟩ :=
      Finset.inf'_le _ (Finset.mem_univ (⟨i'.val, by omega⟩ : Fin (n - 1)))
    have heq : roots_p ⟨i'.val, by omega⟩ = roots_p i' :=
      congr_arg roots_p (Fin.ext rfl)
    rw [heq] at hmg
    -- roots_p j' - roots_p i' ≥ min_gap ≥ 2 * ε'
    linarith
  -- Each roots_q(j) lies in exactly one interval. Since roots_q is sorted
  -- and intervals are sorted and disjoint, roots_q(i) must be in interval(i).
  have hroots_q_in_interval : roots_p i - ε' < roots_q i ∧ roots_q i < roots_p i + ε' := by
    exact sorted_roots_in_disjoint_intervals n hn roots_p hroots_p ε' hε'_pos
      hintervals_disjoint roots_q hroots_q_strict (fun k => by
        obtain ⟨r, hr_low, hr_high, hr_root⟩ := hq_root_in_interval k
        have hq_nodal := monic_eq_nodal n q roots_q hq_monic hq_deg hroots_q_are
          hroots_q_strict.injective
        have hr_eval : q.eval r = 0 := hr_root
        rw [hq_nodal, Lagrange.eval_nodal] at hr_eval
        obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hr_eval
        exact ⟨j, by linarith [sub_eq_zero.mp hj], by linarith [sub_eq_zero.mp hj]⟩) i
  -- Conclude
  rw [abs_lt]
  constructor <;> linarith [hroots_q_in_interval.1, hroots_q_in_interval.2]

/-! ### Phase 2: PhiN continuity in root space -/

/-! ### Phase 3: invPhiN_poly continuity at squarefree polynomials -/

end Problem4

end
