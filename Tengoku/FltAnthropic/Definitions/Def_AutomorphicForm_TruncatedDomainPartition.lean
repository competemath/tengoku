import Tengoku
import Tengoku.FltAnthropic.Definitions.Def_AutomorphicForm_FundamentalDomainVolume

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

open MeasureTheory Set ModularGroup UpperHalfPlane Filter
open scoped MatrixGroups Modular Pointwise NNReal ENNReal Topology

noncomputable section

namespace FLT.TruncatedDomainPartition

def cuspNeighbourhood (T : ℝ) : Set ℍ := {z | z ∈ 𝒟 ∧ T < z.im}

/--
@isnad1 id=iff.0h2v.s4.81a34d211157 from=translated src=- shape=c59363c4 vocab=28599f90
-/
theorem mem_cuspNeighbourhood_iff {T : ℝ} {z : ℍ} :
    z ∈ cuspNeighbourhood T ↔ z ∈ 𝒟 ∧ T < z.im := Iff.rfl

/--
@isnad1 id=eq.0h1v.s3.22aa572c216b from=translated src=- shape=e1e0e5d5 vocab=6b2f6c23
-/
theorem cuspNeighbourhood_eq_diff (T : ℝ) :
    cuspNeighbourhood T = 𝒟 \ truncatedFundamentalDomain T := by
  ext z
  simp only [cuspNeighbourhood, Set.mem_ofPred_eq, Set.mem_sdiff, truncatedFundamentalDomain,
    not_and, not_le]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, fun _ => h'⟩, fun ⟨h, h'⟩ => ⟨h, h' h⟩⟩

/--
@isnad1 id=eq.0h1v.s3.99bda9b3d444 from=translated src=- shape=e05098c9 vocab=3b86ae6e
-/
theorem truncated_union_cuspNeighbourhood (T : ℝ) :
    truncatedFundamentalDomain T ∪ cuspNeighbourhood T = 𝒟 := by
  ext z
  simp only [Set.mem_union, truncatedFundamentalDomain, Set.mem_ofPred_eq, cuspNeighbourhood]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  · intro h
    rcases le_or_gt z.im T with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩

/--
@isnad1 id=disjoint.0h1v.s5.8202cf287558 from=translated src=- shape=ffc59986 vocab=3d858f88
-/
theorem disjoint_truncated_cuspNeighbourhood (T : ℝ) :
    Disjoint (truncatedFundamentalDomain T) (cuspNeighbourhood T) := by
  rw [Set.disjoint_left]
  rintro z ⟨-, hle⟩ ⟨-, hlt⟩
  exact absurd hle (not_le.mpr hlt)

/--
@isnad1 id=measurab.0h1v.s2.2aa7b6c12cb7 from=translated src=- shape=1a6c1393 vocab=0593dd40
-/
theorem measurableSet_truncatedFundamentalDomain (T : ℝ) :
    MeasurableSet (truncatedFundamentalDomain T) :=
  (isCompact_truncatedFundamentalDomain T).isClosed.measurableSet

/--
@isnad1 id=measurab.0h0v.s2.f622286fa522 from=translated src=- shape=25b03439 vocab=3b876b6e
-/
theorem measurableSet_fd : MeasurableSet 𝒟 :=
  ModularGroup.isClosed_fd.measurableSet

/--
@isnad1 id=measurab.0h1v.s2.3a12ae165c37 from=translated src=- shape=1a6c1393 vocab=ab7735a0
-/
theorem measurableSet_cuspNeighbourhood (T : ℝ) :
    MeasurableSet (cuspNeighbourhood T) := by
  rw [cuspNeighbourhood_eq_diff]
  exact measurableSet_fd.diff (measurableSet_truncatedFundamentalDomain T)

/--
@isnad1 id=eq.0h1v.s6.e5c84a96306b from=translated src=- shape=5cc1d926 vocab=5c288ecc
-/
theorem volume_fd_eq_add (T : ℝ) :
    volume 𝒟 =
      volume (truncatedFundamentalDomain T) + volume (cuspNeighbourhood T) := by
  rw [← truncated_union_cuspNeighbourhood T,
    measure_union (disjoint_truncated_cuspNeighbourhood T) (measurableSet_cuspNeighbourhood T)]

/--
@isnad1 id=le.0h1v.s5.0b95a8f06c7b from=translated src=- shape=09283f75 vocab=35e357d6
-/
theorem cuspNeighbourhood_subset_verticalStrip (T : ℝ) :
    cuspNeighbourhood T ⊆ UpperHalfPlane.verticalStrip (1 / 2) T := by
  rintro z ⟨hz, hT⟩
  exact ⟨hz.2, hT.le⟩

/--
@isnad1 id=le.2h2v.s6.378850d7d334 from=translated src=- shape=e90a7796 vocab=2cf2b4da
-/
theorem volume_verticalStrip_le {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) :
    volume (UpperHalfPlane.verticalStrip A a) ≤ ENNReal.ofReal (4 * A / a) := by
  calc volume (UpperHalfPlane.verticalStrip A a)
      ≤ volume (⋃ n : ℕ, FLT.FundamentalDomainVolume.band A a n) :=
        measure_mono (FLT.FundamentalDomainVolume.verticalStrip_subset_iUnion_band A ha)
    _ ≤ ∑' n : ℕ, volume (FLT.FundamentalDomainVolume.band A a n) := measure_iUnion_le _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (2 * A * (a⁻¹ * (1 / 2) ^ n)) :=
        tsum_le_tsum fun n => FLT.FundamentalDomainVolume.volume_band_le hA ha n
    _ = ∑' n : ℕ, ENNReal.ofReal (2 * A * a⁻¹) * ENNReal.ofReal ((1 / 2) ^ n) :=
        tsum_congr fun n => by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
    _ = ENNReal.ofReal (2 * A * a⁻¹) * ∑' n : ℕ, ENNReal.ofReal ((1 / 2) ^ n) :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (2 * A * a⁻¹) * ∑' n : ℕ, ENNReal.ofReal (1 / 2) ^ n :=
        congrArg _ (tsum_congr fun n => ENNReal.ofReal_pow (by norm_num) n)
    _ = ENNReal.ofReal (2 * A * a⁻¹) * (1 - ENNReal.ofReal (1 / 2))⁻¹ := by
        rw [ENNReal.tsum_geometric]
    _ = ENNReal.ofReal (2 * A * a⁻¹) * 2 := by
        congr 1
        rw [show ((1 : ℝ) / 2) = (2 : ℝ)⁻¹ by norm_num,
          ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat,
          ENNReal.one_sub_inv_two, inv_inv]
    _ = ENNReal.ofReal (4 * A / a) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by
            rw [ENNReal.ofReal_ofNat],
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring

/--
@isnad1 id=le.1h1v.s5.a8bf1a0f5aae from=translated src=- shape=583a2df7 vocab=c214b2a6
-/
theorem volume_cuspNeighbourhood_le {T : ℝ} (hT : 0 < T) :
    volume (cuspNeighbourhood T) ≤ ENNReal.ofReal (2 / T) := by
  refine le_trans (measure_mono (cuspNeighbourhood_subset_verticalStrip T)) ?_
  refine le_trans (volume_verticalStrip_le (by norm_num) hT) ?_
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

/--
@isnad1 id=lt.1h1v.s5.9b448b608773 from=translated src=- shape=6da3bd9a vocab=f018a3cc
-/
theorem volume_cuspNeighbourhood_lt_top {T : ℝ} (hT : 0 < T) :
    volume (cuspNeighbourhood T) < ⊤ :=
  lt_of_le_of_lt (volume_cuspNeighbourhood_le hT) ENNReal.ofReal_lt_top

/--
@isnad1 id=tendsto.0h0v.s5.b554abb596ef from=translated src=- shape=8e48357f vocab=be95dd59
-/
theorem tendsto_volume_cuspNeighbourhood :
    Tendsto (fun T : ℝ => volume (cuspNeighbourhood T)) atTop (𝓝 0) := by
  have h2T : Tendsto (fun T : ℝ => ENNReal.ofReal (2 / T)) atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ENNReal.ofReal 0 by simp]
    refine ENNReal.tendsto_ofReal ?_
    have h := tendsto_inv_atTop_zero.const_mul (2 : ℝ)
    simp only [← div_eq_mul_inv, mul_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2T
    (Filter.Eventually.of_forall fun T => zero_le) ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
  exact volume_cuspNeighbourhood_le hT

def unipotentDiagonalSum (k : ℍ → ℍ → ℝ≥0∞) (z : ℍ) : ℝ≥0∞ :=
  ∑' n : ℤ, if n = 0 then 0 else k z ((n : ℝ) +ᵥ z)

/--
@isnad1 id=eq.0h1v.s4.be3ba32ca5fa from=translated src=- shape=07028cc9 vocab=fdd56cba
-/
@[simp] theorem unipotentDiagonalSum_zero (z : ℍ) :
    unipotentDiagonalSum (fun _ _ => 0) z = 0 := by
  simp [unipotentDiagonalSum]

private def divBand (Y₀ : ℝ) (j : ℕ) : Set ℍ :=
  {z | |z.re| < 1 / 2 ∧ Y₀ * 2 ^ j < z.im ∧ z.im < Y₀ * 2 ^ (j + 1)}

private lemma unipotentDiagonalSum_le_of_bounded
    (k : ℍ → ℍ → ℝ≥0∞) {M : ℝ≥0∞} {c : ℝ}
    (hbd : ∀ z w, k z w ≤ M)
    (hsupp : ∀ (z : ℍ) (n : ℤ), c * z.im < |(n : ℝ)| → k z ((n : ℝ) +ᵥ z) = 0)
    {N : ℕ} {z : ℍ} (hzN : c * z.im ≤ N) :
    unipotentDiagonalSum k z ≤ (2 * N + 1) * M := by
  set S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ) with hS
  have hScard : S.card ≤ 2 * N + 1 := by
    rw [hS, Int.card_Icc]
    omega

  have hoff : ∀ n : ℤ, n ∉ S → (if n = 0 then 0 else k z ((n : ℝ) +ᵥ z)) = 0 := by
    intro n hn
    rw [hS, Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    have hn0 : n ≠ 0 := by rcases hn with h | h <;> omega
    rw [ite_eq_right hn0]
    refine hsupp z n ?_
    have hNn : (N : ℝ) < |(n : ℝ)| := by
      rcases hn with h | h
      ·
        have hneg : (n : ℝ) < 0 := by
          have : n < 0 := by omega
          exact_mod_cast this
        rw [abs_of_neg hneg]
        have : (N : ℤ) < -n := by omega
        exact_mod_cast this
      ·
        have hpos : (0 : ℝ) < n := by
          have : 0 < n := by omega
          exact_mod_cast this
        rw [abs_of_pos hpos]
        exact_mod_cast h
    linarith

  rw [unipotentDiagonalSum, tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  calc ∑ n ∈ s, (if n = 0 then 0 else k z ((n : ℝ) +ᵥ z))
      = ∑ n ∈ s ∩ S, (if n = 0 then 0 else k z ((n : ℝ) +ᵥ z)) := by
        refine (Finset.sum_subset Finset.inter_subset_left fun n hn hn' => ?_).symm
        refine hoff n fun hnS => hn' (Finset.mem_inter.mpr ⟨hn, hnS⟩)
    _ ≤ (s ∩ S).card • M := by
        refine Finset.sum_le_card_nsmul _ _ _ fun n _ => ?_
        split
        · exact zero_le
        · exact hbd z _
    _ ≤ ((2 * N + 1) : ℕ) • M := by
        refine nsmul_le_nsmul_left zero_le ?_
        exact le_trans (Finset.card_le_card Finset.inter_subset_right) hScard
    _ = (2 * N + 1) * M := by
        rw [nsmul_eq_mul]
        push_cast
        ring

/--
@isnad1 id=lt.4h4v.s7.2e2fc7fdf5be from=translated src=- shape=1b163c82 vocab=70baf2b0
-/
theorem lintegral_truncated_unipotentDiagonalSum_lt_top
    (k : ℍ → ℍ → ℝ≥0∞) {M : ℝ≥0∞} (hM : M ≠ ⊤) {c : ℝ} (hc : 0 < c)
    (hbd : ∀ z w, k z w ≤ M)
    (hsupp : ∀ (z : ℍ) (n : ℤ), c * z.im < |(n : ℝ)| → k z ((n : ℝ) +ᵥ z) = 0)
    (T : ℝ) :
    ∫⁻ z in truncatedFundamentalDomain T, unipotentDiagonalSum k z ∂volume < ⊤ := by

  set N : ℕ := ⌈c * T⌉₊ with hN
  have hbound : ∀ z ∈ truncatedFundamentalDomain T,
      unipotentDiagonalSum k z ≤ (2 * N + 1) * M := by
    rintro z ⟨-, hzT⟩
    refine unipotentDiagonalSum_le_of_bounded k hbd hsupp ?_
    calc c * z.im ≤ c * T := by nlinarith
      _ ≤ N := Nat.le_ceil _
  calc ∫⁻ z in truncatedFundamentalDomain T, unipotentDiagonalSum k z ∂volume
      ≤ ∫⁻ _ in truncatedFundamentalDomain T, ((2 * N + 1) * M) ∂volume := by
        rw [← lintegral_indicator (measurableSet_truncatedFundamentalDomain T),
          ← lintegral_indicator (measurableSet_truncatedFundamentalDomain T)]
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ truncatedFundamentalDomain T
        · simpa [Set.indicator_of_mem hz] using hbound z hz
        · simp [Set.indicator_of_notMem hz]
    _ = (2 * N + 1) * M * volume (truncatedFundamentalDomain T) := setLIntegral_const _ _
    _ < ⊤ := by
        refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ hM.lt_top) ?_
        · exact (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num)
            (ENNReal.natCast_lt_top N), ENNReal.one_lt_top⟩)
        · exact lt_of_le_of_lt
            (measure_mono fun z hz => hz.1) FLT.FundamentalDomainVolume.volume_fd_lt_top

def windowIndicator : ℍ → ℍ → ℝ≥0∞ := fun z w => if |w.re - z.re| ≤ z.im then 1 else 0

/--
@isnad1 id=le.2h2v.s6.223150ade25e from=translated src=- shape=4b817d8b vocab=b0df2291
-/
theorem windowIndicator_lower (z : ℍ) (n : ℤ) (_ : n ≠ 0) (hn : |(n : ℝ)| ≤ 1 * z.im) :
    (1 : ℝ≥0∞) ≤ windowIndicator z ((n : ℝ) +ᵥ z) := by
  rw [windowIndicator, ite_eq_left]
  rw [UpperHalfPlane.vadd_re]
  simpa using hn

/--
@isnad1 id=eq.1h2v.s6.8d96fa21da2f from=translated src=- shape=6209d4c8 vocab=b62f35f8
-/
theorem windowIndicator_support (z : ℍ) (n : ℤ) (hn : 1 * z.im < |(n : ℝ)|) :
    windowIndicator z ((n : ℝ) +ᵥ z) = 0 := by
  rw [windowIndicator, ite_eq_right]
  rw [UpperHalfPlane.vadd_re]
  simp only [add_sub_cancel_right, not_le]
  simpa using hn

/--
@isnad1 id=ne.0h0v.s5.453d79666145 from=translated src=- shape=ba794a09 vocab=57c5147f
-/
theorem lintegral_fd_unipotentDiagonalSum_zero_ne_top :
    ∫⁻ z in 𝒟, unipotentDiagonalSum (fun _ _ => 0) z ∂volume ≠ ⊤ := by
  simp

end FLT.TruncatedDomainPartition
end
