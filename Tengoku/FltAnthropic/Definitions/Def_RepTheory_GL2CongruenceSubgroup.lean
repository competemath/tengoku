import Tengoku

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

set_option autoImplicit false

open scoped Topology

namespace FLT.SmoothVectors

section EntryBounds

variable (p : ℕ) [Fact p.Prime]

/--
@isnad1 id=eq.1h2v.s6.deda5425cb16 from=translated src=- shape=83a6901a vocab=7588b9ab
-/
theorem norm_eq_one_of_norm_sub_one_lt_one {x : ℚ_[p]} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have hne : ‖x - 1‖ ≠ ‖(1 : ℚ_[p])‖ := by
    rw [norm_one]
    exact ne_of_lt h
  have hmax := Padic.add_eq_max_of_ne hne
  rw [sub_add_cancel] at hmax
  rw [hmax, norm_one, max_eq_right (le_of_lt h)]

/--
@isnad1 id=le.2h4v.s6.acfaab385bf3 from=translated src=- shape=beb5d425 vocab=9368f083
-/
theorem padic_norm_add_le_of_le {x y : ℚ_[p]} {ε : ℝ} (hx : ‖x‖ ≤ ε) (hy : ‖y‖ ≤ ε) :
    ‖x + y‖ ≤ ε :=
  le_trans (Padic.nonarchimedean _ _) (max_le hx hy)

/--
@isnad1 id=le.2h4v.s6.32f7ba6081e0 from=translated src=- shape=1891c4b6 vocab=25ce77e1
-/
theorem padic_norm_mul_le_of_le_of_le_one {x y : ℚ_[p]} {ε : ℝ} (hx : ‖x‖ ≤ ε) (hy : ‖y‖ ≤ 1) :
    ‖x * y‖ ≤ ε := by
  rw [norm_mul]
  calc ‖x‖ * ‖y‖ ≤ ε * 1 :=
        mul_le_mul hx hy (norm_nonneg _) (le_trans (norm_nonneg _) hx)
    _ = ε := mul_one ε

/--
@isnad1 id=le.2h4v.s6.be570df32e5b from=translated src=- shape=29e15dc3 vocab=25ce77e1
-/
theorem padic_norm_mul_le_of_le_one_of_le {x y : ℚ_[p]} {ε : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ ε) :
    ‖x * y‖ ≤ ε := by
  rw [mul_comm]
  exact padic_norm_mul_le_of_le_of_le_one p hy hx

/--
@isnad1 id=le.0h3v.s6.4ad1fb110fc8 from=translated src=- shape=c759d2ea vocab=0c61d43c
-/
theorem norm_matrix_one_entry_le_one (i j : Fin 2) :
    ‖(1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1 := by
  rw [Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h]

/--
@isnad1 id=le.2h5v.s7.7e4be8a678c6 from=translated src=- shape=e15adc2a vocab=ac949abf
-/
theorem norm_entry_le_one_of_sub_entry_le {A : Matrix (Fin 2) (Fin 2) ℚ_[p]} {ε : ℝ}
    (hε : ε ≤ 1) (hA : ∀ i j, ‖(A - 1) i j‖ ≤ ε) (i j : Fin 2) : ‖A i j‖ ≤ 1 := by
  have h : A i j = (A - 1) i j + (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j := by
    rw [Matrix.sub_apply]
    ring
  rw [h]
  exact padic_norm_add_le_of_le p (le_trans (hA i j) hε) (norm_matrix_one_entry_le_one p i j)

/--
@isnad1 id=le.2h7v.s7.4394489d97ea from=translated src=- shape=800dc464 vocab=aaf8a921
-/
theorem norm_matrix_mul_entry_le {A B : Matrix (Fin 2) (Fin 2) ℚ_[p]} {a b : ℝ}
    (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ i j, ‖B i j‖ ≤ b) (i j : Fin 2) :
    ‖(A * B) i j‖ ≤ a * b := by
  have ha0 : (0 : ℝ) ≤ a := le_trans (norm_nonneg _) (hA i j)
  have hb0 : (0 : ℝ) ≤ b := le_trans (norm_nonneg _) (hB i j)
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  refine le_trans (Padic.nonarchimedean _ _) (max_le ?_ ?_) <;>
  · rw [norm_mul]
    exact mul_le_mul (hA _ _) (hB _ _) (norm_nonneg _) ha0

/--
@isnad1 id=eq.2h3v.s8.89b2386cbb62 from=translated src=- shape=8ebc5a14 vocab=0e8e08da
-/
theorem norm_det_eq_one_of_sub_entry_le {ε : ℝ} (hε : ε < 1) (g : GL (Fin 2) ℚ_[p])
    (hg : ∀ i j, ‖((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1) i j‖ ≤ ε) :
    ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ = 1 := by
  set A := (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) with hA
  have hε0 : (0 : ℝ) ≤ ε := le_trans (norm_nonneg _) (hg 0 0)
  have ha : A 0 0 = (A - 1) 0 0 + 1 := by
    rw [Matrix.sub_apply, Matrix.one_apply_eq]
    ring
  have hd : A 1 1 = (A - 1) 1 1 + 1 := by
    rw [Matrix.sub_apply, Matrix.one_apply_eq]
    ring
  have hb : A 0 1 = (A - 1) 0 1 := by
    rw [Matrix.sub_apply, Matrix.one_apply_ne (by decide)]
    ring
  have hc : A 1 0 = (A - 1) 1 0 := by
    rw [Matrix.sub_apply, Matrix.one_apply_ne (by decide)]
    ring
  have hkey : A.det - 1
      = ((A - 1) 0 0 * (A - 1) 1 1 + (A - 1) 0 0)
        + ((A - 1) 1 1 + -((A - 1) 0 1 * (A - 1) 1 0)) := by
    rw [Matrix.det_fin_two, ha, hb, hc, hd]
    ring
  apply norm_eq_one_of_norm_sub_one_lt_one p
  have hbound : ‖A.det - 1‖ ≤ ε := by
    rw [hkey]
    refine padic_norm_add_le_of_le p (padic_norm_add_le_of_le p ?_ (hg 0 0))
      (padic_norm_add_le_of_le p (hg 1 1) ?_)
    · exact padic_norm_mul_le_of_le_of_le_one p (hg 0 0) (le_trans (hg 1 1) (le_of_lt hε))
    · rw [norm_neg]
      exact padic_norm_mul_le_of_le_of_le_one p (hg 0 1) (le_trans (hg 1 0) (le_of_lt hε))
  exact lt_of_le_of_lt hbound hε

/--
@isnad1 id=le.2h5v.s9.13b8cef00e8e from=translated src=- shape=5443460d vocab=1dea2863
-/
theorem norm_inv_entry_le_one_of_sub_entry_le {ε : ℝ} (hε : ε < 1) (g : GL (Fin 2) ℚ_[p])
    (hg : ∀ i j, ‖((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1) i j‖ ≤ ε) (i j : Fin 2) :
    ‖((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1 := by
  have hdet : ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ = 1 :=
    norm_det_eq_one_of_sub_entry_le p hε g hg
  have hentry : ∀ k l, ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) k l‖ ≤ 1 :=
    norm_entry_le_one_of_sub_entry_le p (le_of_lt hε) hg
  have hcoe : ((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p])
      = ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]))⁻¹ := Matrix.coe_units_inv g
  rw [hcoe, Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv]
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, hdet, inv_one, one_mul]
  fin_cases i <;> fin_cases j
  · simpa using hentry 1 1
  · simpa using hentry 0 1
  · simpa using hentry 1 0
  · simpa using hentry 0 0

/--
@isnad1 id=le.2h5v.s9.dcfa1954d919 from=translated src=- shape=07570340 vocab=1dea2863
-/
theorem inv_sub_one_entry_le {ε : ℝ} (hε : ε < 1) (g : GL (Fin 2) ℚ_[p])
    (hg : ∀ i j, ‖((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1) i j‖ ≤ ε) (i j : Fin 2) :
    ‖(((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1) i j‖ ≤ ε := by
  set A := (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) with hA
  set B := ((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) with hB
  have hBA : B * A = 1 := by
    rw [hA, hB, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hfact : B - 1 = B * (1 - A) := by
    rw [mul_sub, mul_one, hBA]
  have hBentry : ∀ k l, ‖B k l‖ ≤ 1 := fun k l =>
    norm_inv_entry_le_one_of_sub_entry_le p hε g hg k l
  have hsub : ∀ k l, ‖(1 - A) k l‖ ≤ ε := by
    intro k l
    have h : (1 - A) k l = -((A - 1) k l) := by
      rw [Matrix.sub_apply, Matrix.sub_apply]
      ring
    rw [h, norm_neg]
    exact hg k l
  rw [hfact, Matrix.mul_apply, Fin.sum_univ_two]
  refine padic_norm_add_le_of_le p ?_ ?_ <;>
    exact padic_norm_mul_le_of_le_one_of_le p (hBentry _ _) (hsub _ _)

end EntryBounds

section CongruenceSubgroup

variable (p : ℕ) [Fact p.Prime]

private theorem radius_pos (n : ℕ) : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  exact zpow_pos hp0 _

private theorem radius_le_one (n : ℕ) : (p : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpinv : (p : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    exact hp1
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact pow_le_one₀ (inv_nonneg.mpr (le_of_lt (lt_trans one_pos hp1))) (le_of_lt hpinv)

private theorem radius_antitone {m n : ℕ} (h : m ≤ n) :
    (p : ℝ) ^ (-(n : ℤ)) ≤ (p : ℝ) ^ (-(m : ℤ)) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast le_of_lt (Fact.out : p.Prime).one_lt
  apply zpow_le_zpow_right₀ hp1
  omega

private theorem radius_lt_one {n : ℕ} (hn : 1 ≤ n) : (p : ℝ) ^ (-(n : ℤ)) < 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpinv : (p : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    exact hp1
  refine lt_of_le_of_lt (radius_antitone p hn) ?_
  rw [Nat.cast_one, zpow_neg, zpow_one]
  exact hpinv

private theorem exists_radius_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (p : ℝ) ^ (-(n : ℤ)) < ε := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpinv : (p : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    exact hp1
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hpinv
  refine ⟨n, ?_⟩
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact hn

def gl2CongruenceSubgroup (n : ℕ) : Subgroup (GL (Fin 2) ℚ_[p]) where
  carrier := {g : GL (Fin 2) ℚ_[p] |
    (∀ i j, ‖((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1) i j‖ ≤ (p : ℝ) ^ (-(n : ℤ))) ∧
    (∀ i j, ‖(((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1) i j‖
      ≤ (p : ℝ) ^ (-(n : ℤ)))}
  one_mem' := by
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun i j => ?_, fun i j => ?_⟩ <;>
    · simp only [inv_one, Units.val_one, sub_self, Matrix.zero_apply, norm_zero]
      exact le_of_lt (radius_pos p n)
  inv_mem' := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg ⊢
    refine ⟨hg.2, ?_⟩
    rw [inv_inv]
    exact hg.1
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_ofPred_eq] at hg hh ⊢
    obtain ⟨hg1, hg2⟩ := hg
    obtain ⟨hh1, hh2⟩ := hh
    have hgentry : ∀ i j, ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1 :=
      norm_entry_le_one_of_sub_entry_le p (radius_le_one p n) hg1
    have hhinventry : ∀ i j,
        ‖((h⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1 :=
      norm_entry_le_one_of_sub_entry_le p (radius_le_one p n) hh2
    constructor
    · intro i j
      have hfact : ((g * h : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1
          = (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) * ((h : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1)
            + ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1) := by
        rw [Units.val_mul, mul_sub, mul_one]
        abel
      rw [hfact, Matrix.add_apply]
      refine padic_norm_add_le_of_le p ?_ (hg1 i j)
      have := norm_matrix_mul_entry_le p hgentry hh1 i j
      rwa [one_mul] at this
    · intro i j
      have hfact : (((g * h)⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1
          = ((h⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p])
              * (((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1)
            + (((h⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1) := by
        rw [mul_inv_rev, Units.val_mul, mul_sub, mul_one]
        abel
      rw [hfact, Matrix.add_apply]
      refine padic_norm_add_le_of_le p ?_ (hh2 i j)
      have := norm_matrix_mul_entry_le p hhinventry hg2 i j
      rwa [one_mul] at this

/--
@isnad1 id=iff.0h3v.s10.bbcd91dc12a6 from=translated src=- shape=fe166604 vocab=75279647
-/
theorem mem_gl2CongruenceSubgroup_iff {n : ℕ} {g : GL (Fin 2) ℚ_[p]} :
    g ∈ gl2CongruenceSubgroup p n ↔
      (∀ i j, ‖((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1) i j‖ ≤ (p : ℝ) ^ (-(n : ℤ))) ∧
      (∀ i j, ‖(((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1) i j‖
        ≤ (p : ℝ) ^ (-(n : ℤ))) :=
  Iff.rfl

/--
@isnad1 id=iff.1h3v.s9.34efc80ebf10 from=translated src=- shape=fe9e315e vocab=15c11a18
-/
theorem mem_gl2CongruenceSubgroup_iff_of_one_le {n : ℕ} (hn : 1 ≤ n) {g : GL (Fin 2) ℚ_[p]} :
    g ∈ gl2CongruenceSubgroup p n ↔
      ∀ i j, ‖((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1) i j‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [mem_gl2CongruenceSubgroup_iff]
  constructor
  · exact fun hg => hg.1
  · intro hg
    exact ⟨hg, inv_sub_one_entry_le p (radius_lt_one p hn) g hg⟩

/--
@isnad1 id=le.1h3v.s8.0143faa8e112 from=translated src=- shape=5173e671 vocab=8e582e01
-/
theorem gl2CongruenceSubgroup_antitone {m n : ℕ} (h : m ≤ n) :
    gl2CongruenceSubgroup p n ≤ gl2CongruenceSubgroup p m := by
  intro g hg
  rw [mem_gl2CongruenceSubgroup_iff] at hg ⊢
  exact ⟨fun i j => le_trans (hg.1 i j) (radius_antitone p h),
    fun i j => le_trans (hg.2 i j) (radius_antitone p h)⟩

/--
@isnad1 id=iff.0h4v.s7.593f7c5312bc from=translated src=- shape=ff2d9106 vocab=ac949abf
-/
theorem norm_sub_one_entry_le_one_iff {M : Matrix (Fin 2) (Fin 2) ℚ_[p]} {i j : Fin 2} :
    ‖(M - 1) i j‖ ≤ 1 ↔ ‖M i j‖ ≤ 1 := by
  constructor
  · intro h
    have heq : M i j = (M - 1) i j + (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j := by
      rw [Matrix.sub_apply]
      ring
    rw [heq]
    exact padic_norm_add_le_of_le p h (norm_matrix_one_entry_le_one p i j)
  · intro h
    rw [Matrix.sub_apply, sub_eq_add_neg]
    refine padic_norm_add_le_of_le p h ?_
    rw [norm_neg]
    exact norm_matrix_one_entry_le_one p i j

/--
@isnad1 id=isopen.0h2v.s8.990d3d54bcda from=translated src=- shape=04e55d0c vocab=d12afde4
-/
theorem isOpen_coe_gl2CongruenceSubgroup (n : ℕ) :
    IsOpen ((gl2CongruenceSubgroup p n : Subgroup (GL (Fin 2) ℚ_[p])) :
      Set (GL (Fin 2) ℚ_[p])) := by
  have hradius : ((p : ℝ) ^ (-(n : ℤ)) : ℝ) ≠ 0 := ne_of_gt (radius_pos p n)
  have hchar : ((gl2CongruenceSubgroup p n : Subgroup (GL (Fin 2) ℚ_[p])) :
        Set (GL (Fin 2) ℚ_[p]))
      = (⋂ i, ⋂ j, {g : GL (Fin 2) ℚ_[p] |
          (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j
            ∈ Metric.closedBall ((1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j)
              ((p : ℝ) ^ (-(n : ℤ)))})
        ∩ (⋂ i, ⋂ j, {g : GL (Fin 2) ℚ_[p] |
          ((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j
            ∈ Metric.closedBall ((1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j)
              ((p : ℝ) ^ (-(n : ℤ)))}) := by
    ext g
    simp only [SetLike.mem_coe, mem_gl2CongruenceSubgroup_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm, Matrix.sub_apply]
  rw [hchar]
  refine IsOpen.inter ?_ ?_
  · refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    exact (IsUltrametricDist.isOpen_closedBall _ hradius).preimage
      (Units.continuous_val.matrix_elem i j)
  · refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    exact (IsUltrametricDist.isOpen_closedBall _ hradius).preimage
      (Units.continuous_coe_inv.matrix_elem i j)

/--
@isnad1 id=isclopen.0h2v.s8.e392effee2c6 from=translated src=- shape=04e55d0c vocab=40162e3e
-/
theorem isClopen_coe_gl2CongruenceSubgroup (n : ℕ) :
    IsClopen ((gl2CongruenceSubgroup p n : Subgroup (GL (Fin 2) ℚ_[p])) :
      Set (GL (Fin 2) ℚ_[p])) :=
  ⟨Subgroup.isClosed_of_isOpen _ (isOpen_coe_gl2CongruenceSubgroup p n),
    isOpen_coe_gl2CongruenceSubgroup p n⟩

private theorem conj_entry_bound {ε : ℝ} {k a : GL (Fin 2) ℚ_[p]}
    (hk : ∀ i j, ‖(k : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1)
    (hk' : ∀ i j, ‖((k⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1)
    (ha : ∀ i j, ‖((a : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1) i j‖ ≤ ε) (i j : Fin 2) :
    ‖(((k * a * k⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1) i j‖ ≤ ε := by
  have hkk : (k : Matrix (Fin 2) (Fin 2) ℚ_[p])
      * ((k⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hfact : ((k * a * k⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1
      = (k : Matrix (Fin 2) (Fin 2) ℚ_[p]) * ((a : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1)
          * ((k⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
    rw [Units.val_mul, Units.val_mul, mul_sub, mul_one, sub_mul, hkk]
  rw [hfact]
  have h1 : ∀ i' j', ‖((k : Matrix (Fin 2) (Fin 2) ℚ_[p])
      * ((a : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1)) i' j'‖ ≤ ε := by
    intro i' j'
    have := norm_matrix_mul_entry_le p hk ha i' j'
    rwa [one_mul] at this
  have h2 := norm_matrix_mul_entry_le p h1 hk' i j
  rwa [mul_one] at h2

/--
@isnad1 id=mem.2h4v.s10.14f9c6ef6310 from=translated src=- shape=cd32a81c vocab=08f2e8e1
-/
theorem conj_mem_gl2CongruenceSubgroup {n : ℕ} {k g : GL (Fin 2) ℚ_[p]}
    (hk : k ∈ gl2CongruenceSubgroup p 0) (hg : g ∈ gl2CongruenceSubgroup p n) :
    k * g * k⁻¹ ∈ gl2CongruenceSubgroup p n := by
  rw [mem_gl2CongruenceSubgroup_iff] at hk hg ⊢
  obtain ⟨hk1, hk2⟩ := hk
  obtain ⟨hg1, hg2⟩ := hg
  have hradius0 : ((p : ℝ) ^ (-((0 : ℕ) : ℤ)) : ℝ) = 1 := by norm_num
  rw [hradius0] at hk1 hk2
  have hkentry : ∀ i j, ‖(k : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1 := fun i j =>
    (norm_sub_one_entry_le_one_iff p).mp (hk1 i j)
  have hkinventry : ∀ i j,
      ‖((k⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1 := fun i j =>
    (norm_sub_one_entry_le_one_iff p).mp (hk2 i j)
  constructor
  · exact conj_entry_bound p hkentry hkinventry hg1
  · intro i j
    have hrw : ((k * g * k⁻¹ : GL (Fin 2) ℚ_[p]))⁻¹ = k * g⁻¹ * k⁻¹ := by
      rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
    rw [hrw]
    exact conj_entry_bound p hkentry hkinventry hg2 i j

/--
@isnad1 id=normal.0h2v.s9.15fb35906076 from=translated src=- shape=1752361e vocab=ef95b079
-/
theorem normal_subgroupOf_gl2CongruenceSubgroup (n : ℕ) :
    ((gl2CongruenceSubgroup p n).subgroupOf (gl2CongruenceSubgroup p 0)).Normal := by
  constructor
  intro h hh k
  rw [Subgroup.mem_subgroupOf] at hh ⊢
  have hcoe : ((k * h * k⁻¹ : gl2CongruenceSubgroup p 0) : GL (Fin 2) ℚ_[p])
      = (k : GL (Fin 2) ℚ_[p]) * (h : GL (Fin 2) ℚ_[p]) * ((k : GL (Fin 2) ℚ_[p]))⁻¹ := by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
  rw [hcoe]
  exact conj_mem_gl2CongruenceSubgroup p k.2 hh

noncomputable def gl2UnipotentPadic (x : ℚ_[p]) : GL (Fin 2) ℚ_[p] :=
  ⟨!![1, x; 0, 1], !![1, -x; 0, 1], by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two], by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/--
@isnad1 id=eq.0h2v.s8.17efc980052a from=translated src=- shape=997d3d2b vocab=ef9baa32
-/
@[simp]
theorem coe_gl2UnipotentPadic (x : ℚ_[p]) :
    ((gl2UnipotentPadic p x : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p])
      = !![1, x; 0, 1] :=
  rfl

/--
@isnad1 id=eq.0h2v.s9.86d39eddd666 from=translated src=- shape=6aede848 vocab=ec2f7aa5
-/
@[simp]
theorem coe_gl2UnipotentPadic_inv (x : ℚ_[p]) :
    (((gl2UnipotentPadic p x)⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p])
      = !![1, -x; 0, 1] :=
  rfl

/--
@isnad1 id=mem.1h3v.s8.8044a071da07 from=translated src=- shape=59a25b77 vocab=4730a56c
-/
theorem gl2UnipotentPadic_mem_gl2CongruenceSubgroup {x : ℚ_[p]} {n : ℕ}
    (hx : ‖x‖ ≤ (p : ℝ) ^ (-(n : ℤ))) :
    gl2UnipotentPadic p x ∈ gl2CongruenceSubgroup p n := by
  have hsub : ((gl2UnipotentPadic p x : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1
      = !![0, x; 0, 0] := by
    rw [coe_gl2UnipotentPadic]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.sub_apply]
  have hsubinv :
      (((gl2UnipotentPadic p x)⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1
      = !![0, -x; 0, 0] := by
    rw [coe_gl2UnipotentPadic_inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.sub_apply]
  rw [mem_gl2CongruenceSubgroup_iff]
  constructor
  · intro i j
    rw [hsub]
    fin_cases i <;> fin_cases j
    · simp
    · simpa using hx
    · simp
    · simp
  · intro i j
    rw [hsubinv]
    fin_cases i <;> fin_cases j
    · simp
    · simpa using hx
    · simp
    · simp

/--
@isnad1 id=ne.1h2v.s7.af928139566c from=translated src=- shape=62ac4edc vocab=1bf131e5
-/
theorem gl2UnipotentPadic_ne_one {x : ℚ_[p]} (hx : x ≠ 0) : gl2UnipotentPadic p x ≠ 1 := by
  intro h
  have hcoe : ((gl2UnipotentPadic p x : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1
      = ((1 : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1 := by rw [h]
  rw [coe_gl2UnipotentPadic, Units.val_one] at hcoe
  apply hx
  calc x = (!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1 := by simp
    _ = (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1 := hcoe
    _ = 0 := by rw [Matrix.one_apply_ne (by decide)]

/--
@isnad1 id=ne.0h2v.s8.ae972bae21c2 from=translated src=- shape=a65dc5ff vocab=cca8c259
-/
theorem gl2CongruenceSubgroup_ne_bot (n : ℕ) : gl2CongruenceSubgroup p n ≠ ⊥ := by
  intro hbot
  have hp0 : (p : ℚ_[p]) ≠ 0 :=
    (Nat.cast_ne_zero (R := ℚ_[p])).mpr (Fact.out : p.Prime).ne_zero
  have hxne : ((p : ℚ_[p]) ^ n) ≠ 0 := pow_ne_zero n hp0
  have hnormeq : ‖(p : ℚ_[p]) ^ n‖ = (p : ℝ) ^ (-(n : ℤ)) := by
    rw [norm_pow, Padic.norm_p, zpow_neg, zpow_natCast, inv_pow]
  have hmem := gl2UnipotentPadic_mem_gl2CongruenceSubgroup p (n := n) (le_of_eq hnormeq)
  rw [hbot, Subgroup.mem_bot] at hmem
  exact gl2UnipotentPadic_ne_one p hxne hmem

/--
@isnad1 id=lt.0h1v.s8.b270bc0f2234 from=translated src=- shape=fde6ddce vocab=e5b86455
-/
theorem gl2CongruenceSubgroup_one_lt_zero :
    gl2CongruenceSubgroup p 1 < gl2CongruenceSubgroup p 0 := by
  rw [lt_iff_le_and_exists_mem_notMem]
  refine ⟨gl2CongruenceSubgroup_antitone p (Nat.zero_le 1), gl2UnipotentPadic p 1, ?_, ?_⟩
  · refine gl2UnipotentPadic_mem_gl2CongruenceSubgroup p ?_
    rw [norm_one]
    norm_num
  · intro hmem
    rw [mem_gl2CongruenceSubgroup_iff] at hmem
    have h1 := hmem.1 0 1
    rw [coe_gl2UnipotentPadic] at h1
    have heval : ((!![1, (1 : ℚ_[p]); 0, 1] : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1) 0 1 = 1 := by
      simp [Matrix.sub_apply]
    rw [heval, norm_one] at h1
    have hlt : (p : ℝ) ^ (-((1 : ℕ) : ℤ)) < 1 := radius_lt_one p le_rfl
    exact absurd h1 (not_le.mpr hlt)

end CongruenceSubgroup

section NeighbourhoodBasis

variable (p : ℕ) [Fact p.Prime]

/--
@isnad1 id=ex.1h2v.s8.0ff421dc5d4a from=translated src=- shape=238df515 vocab=7776a1be
-/
theorem exists_entrywise_radius_subset_of_mem_nhds_one
    {W : Set (Matrix (Fin 2) (Fin 2) ℚ_[p])}
    (hW : W ∈ 𝓝 (1 : Matrix (Fin 2) (Fin 2) ℚ_[p])) :
    ∃ n : ℕ, ∀ A : Matrix (Fin 2) (Fin 2) ℚ_[p],
      (∀ i j, ‖(A - 1) i j‖ ≤ (p : ℝ) ^ (-(n : ℤ))) → A ∈ W := by
  have hof : Continuous fun f : Fin 2 → Fin 2 → ℚ_[p] =>
      (Matrix.of f : Matrix (Fin 2) (Fin 2) ℚ_[p]) :=
    continuous_matrixOf.mpr continuous_id
  have h1 : (fun f : Fin 2 → Fin 2 → ℚ_[p] => (Matrix.of f : Matrix (Fin 2) (Fin 2) ℚ_[p])) ⁻¹' W
      ∈ 𝓝 (fun i j => (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j) := by
    refine (hof.continuousAt
      (x := fun i j => (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j)).preimage_mem_nhds ?_
    exact hW
  rw [Metric.mem_nhds_iff] at h1
  obtain ⟨ε, hε0, hball⟩ := h1
  obtain ⟨n, hn⟩ := exists_radius_lt p hε0
  refine ⟨n, fun A hA => ?_⟩
  have hmem : (fun i j => A i j)
      ∈ Metric.ball (fun i j => (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j) ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε0]
    intro i
    rw [dist_pi_lt_iff hε0]
    intro j
    rw [dist_eq_norm]
    calc ‖A i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ = ‖(A - 1) i j‖ := by
          rw [Matrix.sub_apply]
      _ ≤ (p : ℝ) ^ (-(n : ℤ)) := hA i j
      _ < ε := hn
  exact hball hmem

/--
@isnad1 id=ex.1h2v.s9.2176022f0218 from=translated src=- shape=d126558c vocab=95972299
-/
theorem exists_gl2CongruenceSubgroup_subset_of_mem_nhds_one
    {U : Set (GL (Fin 2) ℚ_[p])} (hU : U ∈ 𝓝 (1 : GL (Fin 2) ℚ_[p])) :
    ∃ n : ℕ, (gl2CongruenceSubgroup p n : Set (GL (Fin 2) ℚ_[p])) ⊆ U := by
  have hnhds : 𝓝 (1 : GL (Fin 2) ℚ_[p])
      = Filter.comap (Units.embedProduct (Matrix (Fin 2) (Fin 2) ℚ_[p]))
          (𝓝 (Units.embedProduct (Matrix (Fin 2) (Fin 2) ℚ_[p]) 1)) :=
    Units.isInducing_embedProduct.nhds_eq_comap 1
  rw [hnhds, Filter.mem_comap] at hU
  obtain ⟨W, hW, hWsub⟩ := hU
  rw [map_one] at hW
  rw [show (1 : Matrix (Fin 2) (Fin 2) ℚ_[p] × (Matrix (Fin 2) (Fin 2) ℚ_[p])ᵐᵒᵖ)
      = ((1 : Matrix (Fin 2) (Fin 2) ℚ_[p]), (1 : (Matrix (Fin 2) (Fin 2) ℚ_[p])ᵐᵒᵖ)) from rfl,
    nhds_prod_eq, Filter.mem_prod_iff] at hW
  obtain ⟨W₁, hW₁, W₂, hW₂, hprod⟩ := hW
  have hW₂' : (MulOpposite.op : Matrix (Fin 2) (Fin 2) ℚ_[p] →
      (Matrix (Fin 2) (Fin 2) ℚ_[p])ᵐᵒᵖ) ⁻¹' W₂ ∈ 𝓝 (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
    have hcont : Continuous (MulOpposite.op : Matrix (Fin 2) (Fin 2) ℚ_[p] →
        (Matrix (Fin 2) (Fin 2) ℚ_[p])ᵐᵒᵖ) := MulOpposite.continuous_op
    refine (hcont.continuousAt (x := (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]))).preimage_mem_nhds ?_
    rw [MulOpposite.op_one]
    exact hW₂
  obtain ⟨n, hn⟩ := exists_entrywise_radius_subset_of_mem_nhds_one p
    (Filter.inter_mem hW₁ hW₂')
  refine ⟨n, fun g hg => ?_⟩
  rw [SetLike.mem_coe, mem_gl2CongruenceSubgroup_iff] at hg
  apply hWsub
  show Units.embedProduct (Matrix (Fin 2) (Fin 2) ℚ_[p]) g ∈ W
  apply hprod
  rw [Units.embedProduct_apply]
  exact Set.mk_mem_prod (hn _ hg.1).1 (hn _ hg.2).2

/--
@isnad1 id=hasbasis.0h1v.s9.3ee3941f5ae1 from=translated src=- shape=666d2f78 vocab=52139549
-/
theorem hasBasis_nhds_one_gl2CongruenceSubgroup :
    (𝓝 (1 : GL (Fin 2) ℚ_[p])).HasBasis (fun _ : ℕ => True)
      (fun n => (gl2CongruenceSubgroup p n : Set (GL (Fin 2) ℚ_[p]))) := by
  constructor
  intro t
  constructor
  · intro ht
    obtain ⟨n, hn⟩ := exists_gl2CongruenceSubgroup_subset_of_mem_nhds_one p ht
    exact ⟨n, trivial, hn⟩
  · rintro ⟨n, -, hsub⟩
    refine Filter.mem_of_superset ?_ hsub
    exact (isOpen_coe_gl2CongruenceSubgroup p n).mem_nhds (Subgroup.one_mem _)

end NeighbourhoodBasis

end FLT.SmoothVectors
