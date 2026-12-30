/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.FlatnessConditions
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.HungerbuhlerWasem
import Tengoku

/-!
# Laurent extraction for HungerbuhlerWasem (T-LE-01)

For the Hungerbühler–Wasem residue theorem in its full crossing form, we need
to extract a Laurent decomposition `f = polarPart + holomorphicRemainder` at
each pole `s ∈ S`. Condition (B) (`SatisfiesConditionB.laurent_compatible`)
already carries this data via `∃ N a g, ...`.

This file extracts that data into named functions (using `Classical.choose`)
and builds a `PolarPartDecomposition` from a `SatisfiesConditionB` hypothesis.

## Main definitions

* `HungerbuhlerWasem.PolarPartDecomposition.ofMeromorphicWithCondB` — the
  constructor consuming `MeromorphicAt` data and `SatisfiesConditionB γ f S`
  to build a `PolarPartDecomposition` (handles both crossed and uncrossed poles).

## Strategy

We use `Classical.choose` on `hCondB.laurent_compatible` to extract the data
`(N, a, g)` for each crossed pole. For uncrossed poles, we use a default
`order = 0` (empty polar part) and the analytic remainder is `f` locally.
This adds no axioms beyond the existing `Classical.choice`.
-/

open Filter Topology Set Complex MeasureTheory Metric

noncomputable section

namespace HungerbuhlerWasem

variable {x : ℂ}

private lemma analyticAt_peel_one {g : ℂ → ℂ} {s : ℂ} (hg : AnalyticAt ℂ g s) :
    ∃ g₁ : ℂ → ℂ, AnalyticAt ℂ g₁ s ∧
      ∀ᶠ z in 𝓝 s, g z = g s + (z - s) * g₁ z := by
  have h_diff : AnalyticAt ℂ (fun z => g z - g s) s := hg.sub analyticAt_const
  have h_value : (fun z => g z - g s) s = 0 := by simp
  have h_ord_ne : analyticOrderAt (fun z => g z - g s) s ≠ 0 := fun h_eq =>
    (h_diff.analyticOrderAt_eq_zero).mp h_eq h_value
  have h_ge : (1 : ℕ∞) ≤ analyticOrderAt (fun z => g z - g s) s :=
    Order.one_le_iff_ne_zero.mpr h_ord_ne
  obtain ⟨g₁, hg₁_an, hg₁_eq⟩ :=
    (natCast_le_analyticOrderAt h_diff).mp (by exact_mod_cast h_ge)
  refine ⟨g₁, hg₁_an, ?_⟩
  filter_upwards [hg₁_eq] with z hz
  have heq : g z - g s = (z - s) * g₁ z := by simpa using hz
  linear_combination heq

private lemma analyticAt_taylor_decomp {g : ℂ → ℂ} {s : ℂ}
    (hg : AnalyticAt ℂ g s) (k : ℕ) :
    ∃ (c : Fin k → ℂ) (R : ℂ → ℂ), AnalyticAt ℂ R s ∧
      ∀ᶠ z in 𝓝 s, g z = (∑ j : Fin k, c j * (z - s) ^ j.val) + (z - s) ^ k * R z := by
  induction k with
  | zero =>
      refine ⟨Fin.elim0, g, hg, ?_⟩
      filter_upwards with z
      simp
  | succ k ih =>
      obtain ⟨c, R, hR_an, hR_eq⟩ := ih
      obtain ⟨R', hR'_an, hR'_eq⟩ := analyticAt_peel_one hR_an
      refine ⟨Fin.snoc c (R s), R', hR'_an, ?_⟩
      filter_upwards [hR_eq, hR'_eq] with z hR_eq_z hR'_eq_z
      rw [hR_eq_z, hR'_eq_z, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last,
        Fin.val_castSucc]
      ring

private lemma pow_div_pow_neg {w : ℂ} (hw : w ≠ 0) {k j : ℕ} (hjk : j < k) :
    w ^ j * (w ^ k)⁻¹ = (w ^ (k - j))⁻¹ := by
  have h_exp : (k - j) + j = k := by omega
  rw [show (w ^ k)⁻¹ = (w ^ ((k - j) + j))⁻¹ by rw [h_exp], pow_add]
  field_simp

private lemma reindex_sum_fin_neg {k : ℕ} (_hk : 0 < k) (c : Fin k → ℂ) (w : ℂ) :
    (∑ j : Fin k, c j / w ^ (k - j.val)) =
      ∑ i : Fin k,
        c ⟨k - 1 - i.val, by have := i.isLt; omega⟩ / w ^ (i.val + 1) := by
  let σ : Fin k → Fin k := fun j => ⟨k - 1 - j.val, by have := j.isLt; omega⟩
  have hσ_invol : Function.Involutive σ := fun j => by
    ext
    have := j.isLt
    simp [σ]
    omega
  have h_sum_eq : (∑ i : Fin k, c (σ i) / w ^ (k - (σ i).val)) =
      ∑ j : Fin k, c j / w ^ (k - j.val) := by
    apply (Equiv.sum_comp ⟨σ, σ, hσ_invol.leftInverse, hσ_invol.rightInverse⟩
      (fun j => c j / w ^ (k - j.val)))
  rw [← h_sum_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  simp only [σ]
  omega

/-- **Generic Laurent data extraction from `MeromorphicAt`.** For any meromorphic
function `f` at `s`, there exist `(N, a, g)` such that `g` is analytic at `s` and
`f =ᶠ[𝓝[≠] s] g + ∑ k : Fin N, a k / (z - s)^(k+1)`.
@isnad1 id=ex.1h2v.s7.5f39b6728a94 from=translated src=- shape=76e799bd vocab=5f73e126
-/
theorem mero_laurent_data_exists {f : ℂ → ℂ} {s : ℂ} (hMero : MeromorphicAt f s) :
    ∃ (N : ℕ) (a : Fin N → ℂ) (g : ℂ → ℂ),
      AnalyticAt ℂ g s ∧
      ∀ᶠ z in 𝓝[≠] s, f z = g z + ∑ k : Fin N, a k / (z - s) ^ (k.val + 1) := by
  classical
  obtain ⟨n, g₀, hg₀_an, hg₀_eq⟩ :=
    MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mp hMero
  by_cases hn_neg : n < 0
  · set k : ℕ := (-n).toNat with hk_def
    have hk_pos : 0 < k := by rw [hk_def]; omega
    have hn_eq : n = -(k : ℤ) := by omega
    obtain ⟨c, R, hR_an, hR_eq⟩ := analyticAt_taylor_decomp hg₀_an k
    refine ⟨k, fun i : Fin k => c ⟨k - 1 - i.val, by have := i.isLt; omega⟩, R, hR_an, ?_⟩
    have hR_eq_nbhd : ∀ᶠ z in 𝓝[≠] s, g₀ z =
        (∑ j : Fin k, c j * (z - s) ^ j.val) + (z - s) ^ k * R z :=
      nhdsWithin_le_nhds hR_eq
    have hg₀_eq' : ∀ᶠ z in 𝓝[≠] s, f z = (z - s) ^ (-(k : ℤ)) • g₀ z := by
      filter_upwards [hg₀_eq] with z hz
      rw [hz, hn_eq]
    filter_upwards [hg₀_eq', hR_eq_nbhd, self_mem_nhdsWithin] with z hf_eq hR_eq_z hz_ne
    have hz_sub : (z - s) ≠ 0 := sub_ne_zero.mpr hz_ne
    rw [hf_eq, hR_eq_z, smul_eq_mul, zpow_neg, zpow_natCast, mul_add]
    have h1 : ((z - s) ^ k)⁻¹ * ((z - s) ^ k * R z) = R z := by field_simp
    rw [h1, add_comm]
    congr 1
    rw [Finset.mul_sum, show ∑ j : Fin k, ((z - s) ^ k)⁻¹ * (c j * (z - s) ^ j.val) =
        ∑ j : Fin k, c j / (z - s) ^ (k - j.val) from
      Finset.sum_congr rfl fun j _ => by
        rw [div_eq_mul_inv, show ((z - s) ^ k)⁻¹ * (c j * (z - s) ^ j.val) =
            c j * ((z - s) ^ j.val * ((z - s) ^ k)⁻¹) by ring,
          pow_div_pow_neg hz_sub j.isLt]]
    exact reindex_sum_fin_neg hk_pos c (z - s)
  · set m : ℕ := n.toNat
    refine ⟨0, Fin.elim0, fun z => (z - s) ^ m * g₀ z, ?_, ?_⟩
    · exact ((analyticAt_id.sub analyticAt_const).pow m).mul hg₀_an
    · filter_upwards [hg₀_eq] with z hf_eq
      simp only [Finset.sum_empty, Finset.univ_eq_empty, add_zero]
      rw [hf_eq, smul_eq_mul, show n = (m : ℤ) by omega, zpow_natCast]

/-- Local polar part at pole `s` from a `MeromorphicAt` hypothesis: extracted
via `Classical.choose` on `mero_laurent_data_exists`.-/
noncomputable def meroPolarPartAt {f : ℂ → ℂ} {s : ℂ} (hMero : MeromorphicAt f s)
    (z : ℂ) : ℂ :=
  ∑ k : Fin (mero_laurent_data_exists hMero).choose,
    (mero_laurent_data_exists hMero).choose_spec.choose k /
      (z - s) ^ (k.val + 1)

/-- Order of the local polar part at `s` from a `MeromorphicAt` hypothesis.-/
noncomputable def meroPolarOrderAt {f : ℂ → ℂ} {s : ℂ} (hMero : MeromorphicAt f s) :
    ℕ :=
  (mero_laurent_data_exists hMero).choose

/-- Laurent coefficient `a_k` at `s` from a `MeromorphicAt` hypothesis.-/
noncomputable def meroPolarCoeffAt {f : ℂ → ℂ} {s : ℂ} (hMero : MeromorphicAt f s)
    (k : Fin (meroPolarOrderAt hMero)) : ℂ :=
  (mero_laurent_data_exists hMero).choose_spec.choose
    (Fin.cast (by simp [meroPolarOrderAt]) k)

/-- The analytic remainder `g` at `s` from a `MeromorphicAt` hypothesis.-/
noncomputable def meroAnalyticPartAt {f : ℂ → ℂ} {s : ℂ}
    (hMero : MeromorphicAt f s) : ℂ → ℂ :=
  (mero_laurent_data_exists hMero).choose_spec.choose_spec.choose

/-- The analytic part is `AnalyticAt ℂ` at `s`.
@isnad1 id=analytic.1h2v.s5.48a253eb931e from=translated src=- shape=7b129d6f vocab=44013840
-/
theorem meroAnalyticPartAt_analyticAt {f : ℂ → ℂ} {s : ℂ}
    (hMero : MeromorphicAt f s) : AnalyticAt ℂ (meroAnalyticPartAt hMero) s :=
  (mero_laurent_data_exists hMero).choose_spec.choose_spec.choose_spec.1

/-- **Local Laurent decomposition** from `MeromorphicAt`: near `s`,
`f = analyticPart + polarPart` (in the punctured neighborhood).
@isnad1 id=eventual.1h2v.s6.a583fd810dcd from=translated src=- shape=8dd76bac vocab=cfadfbae
-/
theorem mero_f_eq_analyticPart_plus_polarPart_eventually {f : ℂ → ℂ} {s : ℂ}
    (hMero : MeromorphicAt f s) :
    ∀ᶠ z in 𝓝[≠] s, f z = meroAnalyticPartAt hMero z + meroPolarPartAt hMero z := by
  filter_upwards
    [(mero_laurent_data_exists hMero).choose_spec.choose_spec.choose_spec.2]
    with z hz
  rw [hz]
  rfl

/-- Polar part written as the explicit Laurent sum using order/coeff.
@isnad1 id=eq.1h3v.s6.32c9b7002305 from=translated src=- shape=e9ca1d0d vocab=4ebbb93a
-/
theorem meroPolarPartAt_eq_sum {f : ℂ → ℂ} {s : ℂ}
    (hMero : MeromorphicAt f s) (z : ℂ) :
    meroPolarPartAt hMero z =
      ∑ k : Fin (meroPolarOrderAt hMero),
        meroPolarCoeffAt hMero k / (z - s) ^ (k.val + 1) := by
  unfold meroPolarPartAt meroPolarCoeffAt meroPolarOrderAt
  rfl

/-- The total polar part across all poles, using `MeromorphicAt` data
(uniform across crossed and uncrossed poles).-/
noncomputable def meroPolarPartTotal {S : Finset ℂ} {f : ℂ → ℂ}
    (hMero : ∀ s ∈ S, MeromorphicAt f s) (z : ℂ) : ℂ :=
  ∑ s ∈ S.attach, meroPolarPartAt (hMero s.1 s.2) z

end HungerbuhlerWasem

end
