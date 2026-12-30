import Tengoku.NavierStokesEuler.NavierStokes.LocalizedMomentRepair
import Tengoku.NavierStokesEuler.NavierStokes.SmoothMomentRepair
import Tengoku.Seed.MeasureTheory.Group.Integral
import Tengoku.Seed.Topology.Algebra.Module.FiniteDimension
import Tengoku.Seed.Tactic.FinCases

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# A pressure-neutral angular-moment reset

Two identical translated smooth relative bumps repair the angular moment while
preserving the pressure integral exactly. The actual two-row derivative matrix
is proved nonsingular, and the small smooth nonlinear branch is constructed.
-/

noncomputable section

open Set Function Filter MeasureTheory
open scoped BigOperators ContDiff Topology

namespace NavierStokes.AngularMomentReset

abbrev Coeff := Fin 2 → ℝ

def template : ℝ → ℝ := LocalizedMomentRepair.bump (-3 / 10) (3 / 10)

def bump (j : Fin 2) (y : ℝ) : ℝ := template (y - 2 * (j.val : ℝ))

/--
@isnad1 id=contdiff.0h0v.s5.a1f6a3b0b40a from=translated src=- shape=3cea26be vocab=1efb68b4
-/
theorem template_contDiff : ContDiff ℝ ∞ template :=
  LocalizedMomentRepair.bump_contDiff _ _

/--
@isnad1 id=eq.0h0v.s3.0fcd1d51f065 from=translated src=- shape=3c26ae4f vocab=a8423690
-/
theorem template_at_zero : template 0 = 1 := by
  have h := LocalizedMomentRepair.bump_at_center (-3 / 10) (3 / 10)
  norm_num at h
  simpa [template, neg_div] using h

/--
@isnad1 id=le.0h0v.s6.f9e21e24a0ce from=translated src=- shape=8a2e394f vocab=719f4e14
-/
theorem template_support : support template ⊆ Icc (-3 / 20 : ℝ) (3 / 20) := by
  have h := LocalizedMomentRepair.bump_support_subset (-3 / 10) (3 / 10) (by norm_num)
  norm_num [LocalizedMomentRepair.innerLower, LocalizedMomentRepair.innerUpper] at h
  simpa [template, neg_div] using h

/--
@isnad1 id=hascompa.0h0v.s3.9a8077c9c162 from=translated src=- shape=e3d48bcb vocab=03c963d5
-/
theorem template_hasCompactSupport : HasCompactSupport template :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc template_support

/--
@isnad1 id=contdiff.0h1v.s5.916a9e9a8a8c from=translated src=- shape=f03cb502 vocab=b72f77d7
-/
theorem bump_contDiff (j : Fin 2) : ContDiff ℝ ∞ (bump j) :=
  template_contDiff.comp (contDiff_id.sub contDiff_const)

/--
@isnad1 id=le.0h2v.s4.db5bc8edf29e from=translated src=- shape=d4ba7a68 vocab=6e6bb9b6
-/
theorem bump_nonneg (j : Fin 2) (y : ℝ) : 0 ≤ bump j y :=
  LocalizedMomentRepair.bump_nonneg _ _ _

/--
@isnad1 id=le.0h2v.s4.c6324e346f86 from=translated src=- shape=762324f1 vocab=6e6bb9b6
-/
theorem bump_le_one (j : Fin 2) (y : ℝ) : bump j y ≤ 1 :=
  LocalizedMomentRepair.bump_le_one _ _ _

/--
@isnad1 id=le.0h1v.s7.6e00c1014b3c from=translated src=- shape=888e950a vocab=b7ee33d9
-/
theorem bump_support (j : Fin 2) :
    support (bump j) ⊆ Icc (2 * (j.val : ℝ) - 3 / 20) (2 * (j.val : ℝ) + 3 / 20) := by
  intro y hy
  have h := template_support hy
  change (-3 : ℝ) / 20 ≤ y - 2 * (j.val : ℝ) ∧ y - 2 * (j.val : ℝ) ≤ 3 / 20 at h
  constructor <;> linarith [h.1, h.2]

/--
@isnad1 id=hascompa.0h1v.s4.662ac5212240 from=translated src=- shape=6c647723 vocab=073f0e6f
-/
theorem bump_hasCompactSupport (j : Fin 2) : HasCompactSupport (bump j) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (bump_support j)

/--
@isnad1 id=eq.0h1v.s5.6da5f4f67865 from=translated src=- shape=4bfbc13e vocab=21518716
-/
theorem bumps_disjoint (y : ℝ) : bump 0 y * bump 1 y = 0 := by
  by_cases h0 : bump 0 y = 0
  · simp [h0]
  by_cases h1 : bump 1 y = 0
  · simp [h1]
  have hs0 := bump_support 0 h0
  have hs1 := bump_support 1 h1
  norm_num at hs0 hs1
  linarith [hs0.2, hs1.1]

def moment (s : ℝ) : ℝ := ∫ y, Real.exp (s * y) * template y

/--
@isnad1 id=integrab.0h2v.s6.bc6950a58818 from=translated src=- shape=b770bf4d vocab=c2b879e1
-/
theorem weighted_bump_integrable (s : ℝ) (j : Fin 2) :
    Integrable (fun y => Real.exp (s * y) * bump j y) :=
  ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (bump_contDiff j).continuous).integrable_of_hasCompactSupport
      (bump_hasCompactSupport j).mul_left

/--
@isnad1 id=integrab.0h2v.s6.7a4c137c79eb from=translated src=- shape=f9704bf0 vocab=10d5029b
-/
theorem weighted_bump_sq_integrable (s : ℝ) (j : Fin 2) :
    Integrable (fun y => Real.exp (s * y) * (bump j y) ^ 2) := by
  have hc : HasCompactSupport (fun y => (bump j y) ^ 2) := by
    simpa only [pow_two, Pi.mul_def] using (bump_hasCompactSupport j).mul_right (f' := bump j)
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ((bump_contDiff j).continuous.pow 2)).integrable_of_hasCompactSupport hc.mul_left

/--
@isnad1 id=lt.0h1v.s3.789cad567206 from=translated src=- shape=8a62b088 vocab=798520c9
-/
theorem moment_pos (s : ℝ) : 0 < moment s := by
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul template_contDiff.continuous)
    template_hasCompactSupport.mul_left
  · intro y
    exact mul_nonneg (Real.exp_pos _).le (LocalizedMomentRepair.bump_nonneg _ _ _)
  · exact (show Real.exp (s * 0) * template 0 ≠ 0 by simp [template_at_zero])

/-- Translation multiplies an exponential bump moment by its exact exponential factor.
@isnad1 id=eq.0h2v.s6.c5a65f6e0cbf from=translated src=- shape=f690436d vocab=b7f7dc6b
-/
theorem bump_moment (s : ℝ) (j : Fin 2) :
    (∫ y, Real.exp (s * y) * bump j y) =
      Real.exp (s * (2 * (j.val : ℝ))) * moment s := by
  rw [← integral_add_right_eq_self (fun y => Real.exp (s * y) * bump j y)
    (2 * (j.val : ℝ))]
  have hf : (fun y => Real.exp (s * (y + 2 * (j.val : ℝ))) * bump j (y + 2 * (j.val : ℝ))) =
      (fun y => Real.exp (s * (2 * (j.val : ℝ))) * (Real.exp (s * y) * template y)) := by
    funext y
    simp only [bump, add_sub_cancel_right, mul_add, Real.exp_add]
    ring
  rw [hf, integral_const_mul]
  rfl

def angularSlope (lam : ℝ) : ℝ := 1 - lam
def pressureSlope (lam : ℝ) : ℝ := -1 - 2 * lam

/-- The actual derivative matrix of the two integral changes at zero coefficients.-/
def linearMatrix (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![moment (angularSlope lam), Real.exp (2 * angularSlope lam) * moment (angularSlope lam);
      2 * moment (pressureSlope lam),
        2 * (Real.exp (2 * pressureSlope lam) * moment (pressureSlope lam))]

/--
@isnad1 id=eq.0h1v.s6.bbe4ffa2223f from=translated src=- shape=43d4de03 vocab=0c65cca8
-/
theorem linearMatrix_det (lam : ℝ) :
    (linearMatrix lam).det = 2 * moment (angularSlope lam) * moment (pressureSlope lam) *
      (Real.exp (2 * pressureSlope lam) - Real.exp (2 * angularSlope lam)) := by
  simp [linearMatrix, Matrix.det_fin_two]
  ring

/--
@isnad1 id=ne.1h1v.s5.5baaa79ca89d from=translated src=- shape=da2c6230 vocab=1b57f591
-/
theorem linearMatrix_det_ne_zero (lam : ℝ) (hlam : 0 < lam) :
    (linearMatrix lam).det ≠ 0 := by
  rw [linearMatrix_det]
  apply mul_ne_zero
  · exact mul_ne_zero (mul_ne_zero (by norm_num) (moment_pos _).ne') (moment_pos _).ne'
  · apply ne_of_lt
    apply sub_neg.mpr
    apply Real.exp_lt_exp.mpr
    unfold angularSlope pressureSlope
    linarith

/-- The integral derivative is an actual continuous linear equivalence.-/
def linearEquiv (lam : ℝ) (hlam : 0 < lam) : Coeff ≃L[ℝ] Coeff :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := (linearMatrix lam).mulVec
      invFun := (linearMatrix lam)⁻¹.mulVec
      map_add' := Matrix.mulVec_add _
      map_smul' := fun r c => Matrix.mulVec_smul _ r c
      left_inv := fun c => by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
          (isUnit_iff_ne_zero.mpr (linearMatrix_det_ne_zero lam hlam)), Matrix.one_mulVec]
      right_inv := fun c => by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
          (isUnit_iff_ne_zero.mpr (linearMatrix_det_ne_zero lam hlam)), Matrix.one_mulVec] }

def relative (c : Coeff) (y : ℝ) : ℝ := c 0 * bump 0 y + c 1 * bump 1 y

/--
@isnad1 id=contdiff.0h1v.s5.c02e2b17d9bd from=translated src=- shape=1e5679e5 vocab=47bd1f37
-/
theorem relative_contDiff (c : Coeff) : ContDiff ℝ ∞ (relative c) :=
  (contDiff_const.mul (bump_contDiff 0)).add (contDiff_const.mul (bump_contDiff 1))

/--
@isnad1 id=le.0h1v.s6.dccf3a85d363 from=translated src=- shape=ebab8422 vocab=d9ab2944
-/
theorem relative_support (c : Coeff) : support (relative c) ⊆ Icc (-3 / 20 : ℝ) (43 / 20) := by
  intro y hy
  by_cases h0 : bump 0 y = 0
  · have h1 : bump 1 y ≠ 0 := by intro h1; exact hy (by simp [relative, h0, h1])
    have hs := bump_support 1 h1
    norm_num at hs
    constructor <;> linarith [hs.1, hs.2]
  · have hs := bump_support 0 h0
    norm_num at hs
    constructor <;> linarith [hs.1, hs.2]

/--
@isnad1 id=hascompa.0h1v.s3.6904bc9a4979 from=translated src=- shape=8735051e vocab=7ef96a26
-/
theorem relative_hasCompactSupport (c : Coeff) : HasCompactSupport (relative c) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (relative_support c)

def quadraticMoment (lam : ℝ) (j : Fin 2) : ℝ :=
  ∫ y, Real.exp (pressureSlope lam * y) * (bump j y) ^ 2

def quadraticBilin (lam : ℝ) : Coeff →ₗ[ℝ] Coeff →ₗ[ℝ] Coeff where
  toFun c :=
    { toFun := fun d => ![0, quadraticMoment lam 0 * c 0 * d 0 + quadraticMoment lam 1 * c 1 * d 1]
      map_add' := fun d e => by
        ext i
        fin_cases i <;> simp [Pi.add_apply]
        ring
      map_smul' := fun r d => by
        ext i
        fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul]
        ring }
  map_add' c d := by
    ext e i
    fin_cases i <;> simp [Pi.add_apply]
    ring
  map_smul' r c := by
    ext e i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul]
    ring

def quadraticCLM (lam : ℝ) : Coeff →L[ℝ] Coeff →L[ℝ] Coeff :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Coeff) (F' := Coeff)).toLinearMap.comp
      (quadraticBilin lam))

/--
@isnad1 id=eq.1h2v.s8.88d4821df533 from=translated src=- shape=ba2949ee vocab=015c05a7
-/
theorem linearEquiv_apply (lam : ℝ) (hlam : 0 < lam) (c : Coeff) :
    linearEquiv lam hlam c = (linearMatrix lam).mulVec c := rfl

/--
@isnad1 id=eq.0h3v.s10.08c0a43c1786 from=translated src=- shape=a09804a6 vocab=5c423cd3
-/
theorem quadraticCLM_apply (lam : ℝ) (c d : Coeff) :
    quadraticCLM lam c d =
      ![0, quadraticMoment lam 0 * c 0 * d 0 + quadraticMoment lam 1 * c 1 * d 1] := rfl

/--
@isnad1 id=integrab.0h2v.s5.e9449132e624 from=translated src=- shape=a3932268 vocab=204862f7
-/
theorem weighted_relative_integrable (s : ℝ) (c : Coeff) :
    Integrable (fun y => Real.exp (s * y) * relative c y) :=
  ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (relative_contDiff c).continuous).integrable_of_hasCompactSupport
      (relative_hasCompactSupport c).mul_left

/--
@isnad1 id=integrab.0h2v.s6.95cd4be7fe89 from=translated src=- shape=601be73e vocab=e732c859
-/
theorem weighted_relative_sq_integrable (s : ℝ) (c : Coeff) :
    Integrable (fun y => Real.exp (s * y) * (relative c y) ^ 2) := by
  have hc : HasCompactSupport (fun y => (relative c y) ^ 2) := by
    simpa only [pow_two, Pi.mul_def] using (relative_hasCompactSupport c).mul_right (f' := relative c)
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ((relative_contDiff c).continuous.pow 2)).integrable_of_hasCompactSupport hc.mul_left

/--
@isnad1 id=eq.0h2v.s7.4cdc255b14b8 from=translated src=- shape=ff8cb0a0 vocab=2e80368d
-/
theorem relative_moment (s : ℝ) (c : Coeff) :
    (∫ y, Real.exp (s * y) * relative c y) =
      moment s * c 0 + Real.exp (2 * s) * moment s * c 1 := by
  have hf : (fun y => Real.exp (s * y) * relative c y) =
      (fun y => c 0 * (Real.exp (s * y) * bump 0 y) +
        c 1 * (Real.exp (s * y) * bump 1 y)) := by
    funext y
    dsimp [relative]
    ring
  rw [hf, integral_add ((weighted_bump_integrable s 0).const_mul _)
    ((weighted_bump_integrable s 1).const_mul _), integral_const_mul, integral_const_mul,
    bump_moment, bump_moment]
  norm_num
  rw [mul_comm s 2]
  ring

/--
@isnad1 id=eq.0h2v.s7.ea852a02af85 from=translated src=- shape=1016de00 vocab=228f0bd7
-/
theorem relative_square (c : Coeff) (y : ℝ) :
    (relative c y) ^ 2 = (c 0) ^ 2 * (bump 0 y) ^ 2 + (c 1) ^ 2 * (bump 1 y) ^ 2 := by
  calc
    _ = (c 0) ^ 2 * (bump 0 y) ^ 2 + (c 1) ^ 2 * (bump 1 y) ^ 2 +
        2 * c 0 * c 1 * (bump 0 y * bump 1 y) := by dsimp [relative]; ring
    _ = _ := by rw [bumps_disjoint]; ring

/--
@isnad1 id=eq.0h2v.s7.dd44981fae0f from=translated src=- shape=91051522 vocab=26d7f63a
-/
theorem relative_square_moment (lam : ℝ) (c : Coeff) :
    (∫ y, Real.exp (pressureSlope lam * y) * (relative c y) ^ 2) =
      quadraticMoment lam 0 * (c 0) ^ 2 + quadraticMoment lam 1 * (c 1) ^ 2 := by
  have hf : (fun y => Real.exp (pressureSlope lam * y) * (relative c y) ^ 2) =
      (fun y => (c 0) ^ 2 * (Real.exp (pressureSlope lam * y) * (bump 0 y) ^ 2) +
        (c 1) ^ 2 * (Real.exp (pressureSlope lam * y) * (bump 1 y) ^ 2)) := by
    funext y
    rw [relative_square]
    ring
  rw [hf, integral_add ((weighted_bump_sq_integrable _ 0).const_mul _)
    ((weighted_bump_sq_integrable _ 1).const_mul _), integral_const_mul, integral_const_mul]
  dsimp [quadraticMoment]
  ring

/--
@isnad1 id=integrab.0h2v.s6.8aac163833df from=translated src=- shape=f8a15372 vocab=89f0654c
-/
theorem pressure_change_integrable (lam : ℝ) (c : Coeff) :
    Integrable (fun y => Real.exp (pressureSlope lam * y) * ((1 + relative c y) ^ 2 - 1)) := by
  convert! ((weighted_relative_integrable (pressureSlope lam) c).const_mul 2).add
    (weighted_relative_sq_integrable (pressureSlope lam) c) using 1
  ext y
  simp only [Pi.add_apply]
  ring

/--
@isnad1 id=eq.0h2v.s8.31b5c92d4931 from=translated src=- shape=f63ccc5b vocab=80393ff4
-/
theorem pressure_change_moment (lam : ℝ) (c : Coeff) :
    (∫ y, Real.exp (pressureSlope lam * y) * ((1 + relative c y) ^ 2 - 1)) =
      2 * (moment (pressureSlope lam) * c 0 +
        Real.exp (2 * pressureSlope lam) * moment (pressureSlope lam) * c 1) +
      quadraticMoment lam 0 * (c 0) ^ 2 + quadraticMoment lam 1 * (c 1) ^ 2 := by
  have hf : (fun y => Real.exp (pressureSlope lam * y) * ((1 + relative c y) ^ 2 - 1)) =
      (fun y => 2 * (Real.exp (pressureSlope lam * y) * relative c y) +
        Real.exp (pressureSlope lam * y) * (relative c y) ^ 2) := by funext y; ring
  rw [hf, integral_add ((weighted_relative_integrable _ c).const_mul 2)
    (weighted_relative_sq_integrable _ c), integral_const_mul, relative_moment, relative_square_moment]
  ring

/-- The quadratic coefficient map equals the two actual integral changes.
@isnad1 id=eq.1h2v.s11.763cb3a979ec from=translated src=- shape=c8754acf vocab=593b7f2f
-/
theorem moment_map_identity (lam : ℝ) (hlam : 0 < lam) (c : Coeff) :
    linearEquiv lam hlam c + quadraticCLM lam c c =
      ![∫ y, Real.exp (angularSlope lam * y) * relative c y,
        ∫ y, Real.exp (pressureSlope lam * y) * ((1 + relative c y) ^ 2 - 1)] := by
  rw [linearEquiv_apply, quadraticCLM_apply, relative_moment, pressure_change_moment]
  ext i
  fin_cases i <;> simp [linearMatrix, dotProduct, Fin.sum_univ_two]
  ring

def debt (δ : ℝ) : Coeff := ![δ, 0]

/--
@isnad1 id=contdiff.0h0v.s6.b26864acb3f3 from=translated src=- shape=352d7a74 vocab=13ec9b57
-/
theorem debt_contDiff : ContDiff ℝ ∞ debt := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_id
  · exact contDiff_const

/--
@isnad1 id=le.0h1v.s5.7a6f281df35a from=translated src=- shape=77377023 vocab=a462343d
-/
theorem debt_norm_le (δ : ℝ) : ‖debt δ‖ ≤ |δ| := by
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg δ)).mpr
  intro i
  fin_cases i <;> simp [debt]

/-- A smooth small branch is obtained from the proved actual moment derivative,
not from an assumed solution or matrix rank.
@isnad1 id=ex.1h1v.s8.c615cd435f7b from=translated src=- shape=1f2aea54 vocab=41a8ec55
-/
theorem exists_normalized_branch (lam : ℝ) (hlam : 0 < lam) :
    ∃ (c : ℝ → Coeff) (ε K : ℝ), 0 < ε ∧ 0 < K ∧
      ContDiffOn ℝ ∞ c (Ioo (-ε) ε) ∧ c 0 = 0 ∧
      ∀ δ ∈ Ioo (-ε) ε,
        (∫ y, Real.exp (angularSlope lam * y) * relative (c δ) y) = δ ∧
        (∫ y, Real.exp (pressureSlope lam * y) * ((1 + relative (c δ) y) ^ 2 - 1)) = 0 ∧
        ‖c δ‖ ≤ K * |δ| := by
  obtain ⟨c, U, K, hU, h0, hK, hc, hc0, heq⟩ :=
    SmoothMomentRepair.exists_smooth_parameter_branch (E := Coeff) (P := ℝ) 0
      (fun _ => (linearEquiv lam hlam).toContinuousLinearMap)
      (fun _ => quadraticCLM lam) debt contDiff_const contDiff_const debt_contDiff
      (linearEquiv lam hlam) rfl (by ext i; fin_cases i <;> simp [debt])
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  have hsub : Ioo (-ε) ε ⊆ U := by
    intro δ hδ
    apply hεU
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt, Set.mem_Ioo] using hδ
  refine ⟨c, ε, K, hε, hK, hc.mono hsub, hc0, ?_⟩
  intro δ hδ
  obtain ⟨he, hb⟩ := heq δ (hsub hδ)
  change linearEquiv lam hlam (c δ) + quadraticCLM lam (c δ) (c δ) = debt δ at he
  rw [moment_map_identity] at he
  refine ⟨?_, ?_, hb.trans (mul_le_mul_of_nonneg_left (debt_norm_le δ) hK.le)⟩
  · exact congrFun he 0
  · exact congrFun he 1

/--
@isnad1 id=eq.0h2v.s7.8efd5d7611e2 from=translated src=- shape=c8f7fc31 vocab=2324e1d7
-/
theorem relative_deriv (c : Coeff) (y : ℝ) :
    deriv (relative c) y = c 0 * deriv (bump 0) y + c 1 * deriv (bump 1) y := by
  have h0 := (bump_contDiff 0).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h1 := (bump_contDiff 1).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  unfold relative
  rw [deriv_fun_add (h0.differentiableAt.const_mul _) (h1.differentiableAt.const_mul _),
    deriv_const_mul _ h0.differentiableAt, deriv_const_mul _ h1.differentiableAt]

/-- The fixed finite family controls both the relative perturbation and its first derivative.
@isnad1 id=ex.0h0v.s7.65a164f72e36 from=translated src=- shape=fe2ab10e vocab=218c590f
-/
theorem relative_first_jet_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ (c : Coeff) (y : ℝ),
      |relative c y| ≤ D * ‖c‖ ∧ |deriv (relative c) y| ≤ D * ‖c‖ := by
  obtain ⟨D0, hD0, hb0⟩ := LocalizedMomentRepair.smooth_compact_derivative_bound
    (bump 0) (bump_contDiff 0) (bump_hasCompactSupport 0) 1
  obtain ⟨D1, hD1, hb1⟩ := LocalizedMomentRepair.smooth_compact_derivative_bound
    (bump 1) (bump_contDiff 1) (bump_hasCompactSupport 1) 1
  simp only [iteratedDeriv_one] at hb0 hb1
  refine ⟨2 + D0 + D1, by linarith, ?_⟩
  intro c y
  have hc0 : |c 0| ≤ ‖c‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm c 0
  have hc1 : |c 1| ≤ ‖c‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm c 1
  have ha0 : |bump 0 y| ≤ 1 := by rw [abs_of_nonneg (bump_nonneg 0 y)]; exact bump_le_one 0 y
  have ha1 : |bump 1 y| ≤ 1 := by rw [abs_of_nonneg (bump_nonneg 1 y)]; exact bump_le_one 1 y
  constructor
  · calc
      |relative c y| ≤ |c 0| * |bump 0 y| + |c 1| * |bump 1 y| := by
        simpa only [relative, abs_mul] using abs_add_le (c 0 * bump 0 y) (c 1 * bump 1 y)
      _ ≤ ‖c‖ * 1 + ‖c‖ * 1 := add_le_add
        (mul_le_mul hc0 ha0 (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul hc1 ha1 (abs_nonneg _) (norm_nonneg _))
      _ ≤ (2 + D0 + D1) * ‖c‖ := by nlinarith [norm_nonneg c]
  · rw [relative_deriv]
    calc
      _ ≤ |c 0| * |deriv (bump 0) y| + |c 1| * |deriv (bump 1) y| := by
        simpa only [abs_mul] using abs_add_le (c 0 * deriv (bump 0) y) (c 1 * deriv (bump 1) y)
      _ ≤ ‖c‖ * D0 + ‖c‖ * D1 := add_le_add
        (mul_le_mul hc0 (hb0 y) (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul hc1 (hb1 y) (abs_nonneg _) (norm_nonneg _))
      _ ≤ (2 + D0 + D1) * ‖c‖ := by nlinarith [norm_nonneg c]

/--
@isnad1 id=and.3h3v.s7.8477791c63f3 from=translated src=- shape=ad6d5491 vocab=2437a9c0
-/
theorem positive_and_slope_of_small (lam : ℝ) (hlam : 0 < lam) (c : Coeff) (y : ℝ)
    (h0 : |relative c y| ≤ 1 / 2) (h1 : |deriv (relative c) y| ≤ lam / 4) :
    0 < 1 + relative c y ∧ -lam + deriv (relative c) y / (1 + relative c y) ≤ -lam / 2 := by
  have hlo : -(1 / 2 : ℝ) ≤ relative c y := (abs_le.mp h0).1
  have hden : 0 < 1 + relative c y := by linarith
  refine ⟨hden, ?_⟩
  have hd : deriv (relative c) y ≤ lam / 4 := (le_abs_self _).trans h1
  have hratio : deriv (relative c) y / (1 + relative c y) ≤ lam / 2 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  linarith

/-- A constructed branch, with exact normalized integrals and quantitative first-jet control.-/
structure ResetBranch (lam : ℝ) where
  coefficients : ℝ → Coeff
  radius : ℝ
  bound : ℝ
  radius_pos : 0 < radius
  bound_pos : 0 < bound
  smooth : ContDiffOn ℝ ∞ coefficients (Ioo (-radius) radius)
  at_zero : coefficients 0 = 0
  angular : ∀ δ ∈ Ioo (-radius) radius,
    (∫ y, Real.exp (angularSlope lam * y) * relative (coefficients δ) y) = δ
  pressure : ∀ δ ∈ Ioo (-radius) radius,
    (∫ y, Real.exp (pressureSlope lam * y) * ((1 + relative (coefficients δ) y) ^ 2 - 1)) = 0
  coefficient_bound : ∀ δ ∈ Ioo (-radius) radius, ‖coefficients δ‖ ≤ bound * |δ|
  first_jet_bound : ∀ δ ∈ Ioo (-radius) radius, ∀ y,
    |relative (coefficients δ) y| ≤ bound * |δ| ∧
    |deriv (relative (coefficients δ)) y| ≤ bound * |δ|
  small_jets : ∀ δ ∈ Ioo (-radius) radius, ∀ y,
    |relative (coefficients δ) y| ≤ 1 / 2 ∧
    |deriv (relative (coefficients δ)) y| ≤ lam / 4

/-- No branch fields are hypotheses: all of them are constructed from the explicit bumps.
@isnad1 id=nonempty.1h1v.s4.dece111fb70b from=translated src=- shape=c1538fc1 vocab=38f78711
-/
theorem exists_resetBranch (lam : ℝ) (hlam : 0 < lam) : Nonempty (ResetBranch lam) := by
  obtain ⟨c, ε0, K, hε0, hK, hc, hc0, heq⟩ := exists_normalized_branch lam hlam
  obtain ⟨D, hD, hjet⟩ := relative_first_jet_bound
  let b : ℝ := min (1 / 2) (lam / 4)
  let ε : ℝ := min ε0 (b / (D * K))
  let L : ℝ := (1 + D) * K
  have hb : 0 < b := lt_min (by norm_num) (by positivity)
  have hDK : 0 < D * K := mul_pos hD hK
  have hε : 0 < ε := lt_min hε0 (div_pos hb hDK)
  have hL : 0 < L := mul_pos (by linarith) hK
  have hsub : Ioo (-ε) ε ⊆ Ioo (-ε0) ε0 := by
    intro δ hδ
    have he : ε ≤ ε0 := min_le_left _ _
    constructor <;> linarith [hδ.1, hδ.2]
  have htotal : ∀ δ ∈ Ioo (-ε) ε, D * ‖c δ‖ ≤ b := by
    intro δ hδ
    have hnorm := (heq δ (hsub hδ)).2.2
    have habs : |δ| ≤ ε := (abs_lt.mpr hδ).le
    have he : ε ≤ b / (D * K) := min_le_right _ _
    have he' := (le_div_iff₀ hDK).mp he
    nlinarith
  have hcoeff : ∀ δ ∈ Ioo (-ε) ε, ‖c δ‖ ≤ L * |δ| := by
    intro δ hδ
    apply ((heq δ (hsub hδ)).2.2).trans
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg δ)
    dsimp [L]
    nlinarith
  refine ⟨{
    coefficients := c
    radius := ε
    bound := L
    radius_pos := hε
    bound_pos := hL
    smooth := hc.mono hsub
    at_zero := hc0
    angular := fun δ hδ => (heq δ (hsub hδ)).1
    pressure := fun δ hδ => (heq δ (hsub hδ)).2.1
    coefficient_bound := hcoeff
    first_jet_bound := ?_
    small_jets := ?_ }⟩
  · intro δ hδ y
    have hn := (heq δ (hsub hδ)).2.2
    have hL' : D * K ≤ L := by dsimp [L]; nlinarith
    have hbound : D * ‖c δ‖ ≤ L * |δ| :=
      (mul_le_mul_of_nonneg_left hn hD.le).trans
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hL' (abs_nonneg δ))
    exact ⟨(hjet (c δ) y).1.trans hbound, (hjet (c δ) y).2.trans hbound⟩
  · intro δ hδ y
    exact ⟨((hjet (c δ) y).1.trans (htotal δ hδ)).trans (min_le_left _ _),
      ((hjet (c δ) y).2.trans (htotal δ hδ)).trans (min_le_right _ _)⟩

/-- One fixed choice of the proved small branch.-/
def resetBranch (lam : ℝ) (hlam : 0 < lam) : ResetBranch lam :=
  Classical.choice (exists_resetBranch lam hlam)

/-! ## Actual modified angular fields -/

def baseE (lam e0 y : ℝ) : ℝ := e0 * Real.exp ((-1 / 2 - lam) * y)

/-- The first bump is centered at `y0`, and the second at `y0 + 2`.-/
def modifiedE (lam e0 y0 : ℝ) (c : Coeff) (y : ℝ) : ℝ :=
  baseE lam e0 y * (1 + relative c (y - y0))

def radiusX (X0 y : ℝ) : ℝ := X0 * Real.exp y

def baseH (lam e0 X0 y : ℝ) : ℝ := Real.sqrt (2 * radiusX X0 y) * baseE lam e0 y

def modifiedH (lam e0 X0 y0 : ℝ) (c : Coeff) (y : ℝ) : ℝ :=
  Real.sqrt (2 * radiusX X0 y) * modifiedE lam e0 y0 c y

def angularScale (lam e0 X0 y0 : ℝ) : ℝ :=
  X0 * Real.sqrt (2 * X0) * e0 * Real.exp (angularSlope lam * y0)

def logSlope (E : ℝ → ℝ) (y : ℝ) : ℝ := 1 / 2 + deriv E y / E y

/--
@isnad1 id=contdiff.0h2v.s5.a7729b6ad0ca from=translated src=- shape=7c676072 vocab=f9e21dbf
-/
theorem baseE_contDiff (lam e0 : ℝ) : ContDiff ℝ ∞ (baseE lam e0) :=
  contDiff_const.mul (contDiff_const.mul contDiff_id).exp

/--
@isnad1 id=contdiff.0h4v.s5.498d4e870ddb from=translated src=- shape=5bd87c0b vocab=54fb4e82
-/
theorem modifiedE_contDiff (lam e0 y0 : ℝ) (c : Coeff) :
    ContDiff ℝ ∞ (modifiedE lam e0 y0 c) :=
  (baseE_contDiff lam e0).mul
    (contDiff_const.add ((relative_contDiff c).comp (contDiff_id.sub contDiff_const)))

/--
@isnad1 id=lt.1h3v.s4.b3367475a495 from=translated src=- shape=665d5371 vocab=c9966158
-/
theorem baseE_pos (lam e0 y : ℝ) (he0 : 0 < e0) : 0 < baseE lam e0 y :=
  mul_pos he0 (Real.exp_pos _)

/--
@isnad1 id=le.0h4v.s6.bd8f5153a801 from=translated src=- shape=e2a119db vocab=5894d9d4
-/
theorem modifiedE_sub_support (lam e0 y0 : ℝ) (c : Coeff) :
    support (modifiedE lam e0 y0 c - baseE lam e0) ⊆
      Icc (y0 - 3 / 20) (y0 + 43 / 20) := by
  intro y hy
  have hn : relative c (y - y0) ≠ 0 := by
    intro hz
    exact hy (by simp [modifiedE, hz])
  have hs := relative_support c hn
  constructor <;> linarith [hs.1, hs.2]

/--
@isnad1 id=hascompa.0h4v.s5.d2ba8c643e24 from=translated src=- shape=5e2f740d vocab=a8624f1b
-/
theorem modifiedE_sub_hasCompactSupport (lam e0 y0 : ℝ) (c : Coeff) :
    HasCompactSupport (modifiedE lam e0 y0 c - baseE lam e0) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (modifiedE_sub_support lam e0 y0 c)

/-- Choosing `y0 = T - 3` places the whole edit strictly inside `(T - 4, T)`.
@isnad1 id=le.0h4v.s6.2991cd39a122 from=translated src=- shape=3a979bb3 vocab=a02c8250
-/
theorem modifiedE_sub_tsupport (lam e0 y0 : ℝ) (c : Coeff) :
    tsupport (modifiedE lam e0 y0 c - baseE lam e0) ⊆ Ioo (y0 - 1) (y0 + 3) := by
  apply (closure_minimal (modifiedE_sub_support lam e0 y0 c) isClosed_Icc).trans
  intro y hy
  constructor <;> linarith [hy.1, hy.2]

/--
@isnad1 id=eq.1h5v.s6.395b6785faea from=translated src=- shape=0f369c3c vocab=9377cae2
-/
theorem modifiedE_unchanged (lam e0 y0 : ℝ) (c : Coeff) {y : ℝ}
    (hy : y ∉ Ioo (y0 - 1) (y0 + 3)) : modifiedE lam e0 y0 c y = baseE lam e0 y := by
  by_contra hn
  apply hy
  apply modifiedE_sub_tsupport lam e0 y0 c
  exact subset_closure (show (modifiedE lam e0 y0 c - baseE lam e0) y ≠ 0 from sub_ne_zero.mpr hn)

/--
@isnad1 id=hasderiv.0h3v.s6.fb7981d9d2f4 from=translated src=- shape=fb8d3f1a vocab=c2a8c471
-/
theorem baseE_hasDerivAt (lam e0 y : ℝ) :
    HasDerivAt (baseE lam e0) (baseE lam e0 y * (-1 / 2 - lam)) y := by
  convert! (((hasDerivAt_id y).const_mul (-1 / 2 - lam)).exp).const_mul e0 using 1
  simp [baseE]
  ring

/--
@isnad1 id=hasderiv.0h5v.s7.ea2c104a9452 from=translated src=- shape=125e37cf vocab=72063ef8
-/
theorem modifiedE_hasDerivAt (lam e0 y0 : ℝ) (c : Coeff) (y : ℝ) :
    HasDerivAt (modifiedE lam e0 y0 c)
      (baseE lam e0 y * (-1 / 2 - lam) * (1 + relative c (y - y0)) +
        baseE lam e0 y * deriv (relative c) (y - y0)) y := by
  have hr := (((relative_contDiff c).differentiable (by simp)).differentiableAt.hasDerivAt).comp y
    ((hasDerivAt_id y).sub_const y0)
  convert! (baseE_hasDerivAt lam e0 y).mul (hr.const_add 1) using 1
  simp

/--
@isnad1 id=eq.2h5v.s7.691ffa260dc0 from=translated src=- shape=2efac11c vocab=66512ec3
-/
theorem modifiedE_logSlope (lam e0 y0 : ℝ) (c : Coeff) (y : ℝ) (he0 : e0 ≠ 0)
    (hpos : 1 + relative c (y - y0) ≠ 0) :
    logSlope (modifiedE lam e0 y0 c) y =
      -lam + deriv (relative c) (y - y0) / (1 + relative c (y - y0)) := by
  have hb : baseE lam e0 y ≠ 0 := mul_ne_zero he0 (Real.exp_ne_zero _)
  unfold logSlope
  rw [(modifiedE_hasDerivAt lam e0 y0 c y).deriv]
  change 1 / 2 +
    (baseE lam e0 y * (-1 / 2 - lam) * (1 + relative c (y - y0)) +
      baseE lam e0 y * deriv (relative c) (y - y0)) /
    (baseE lam e0 y * (1 + relative c (y - y0))) = _
  field_simp ; ring

/--
@isnad1 id=eq.0h3v.s6.74ab7160b3a2 from=translated src=- shape=ea74326a vocab=3ecc33f3
-/
theorem weighted_translate_integral (s y0 : ℝ) (f : ℝ → ℝ) :
    (∫ y, Real.exp (s * y) * f (y - y0)) =
      Real.exp (s * y0) * ∫ y, Real.exp (s * y) * f y := by
  rw [← integral_add_right_eq_self (fun y => Real.exp (s * y) * f (y - y0)) y0]
  have hf : (fun y => Real.exp (s * (y + y0)) * f (y + y0 - y0)) =
      (fun y => Real.exp (s * y0) * (Real.exp (s * y) * f y)) := by
    funext y
    simp only [add_sub_cancel_right, mul_add, Real.exp_add]
    ring
  rw [hf, integral_const_mul]

/--
@isnad1 id=eq.0h3v.s6.03596b7713ba from=translated src=- shape=8ef6cf04 vocab=cb50cfe7
-/
theorem baseE_square (lam e0 y : ℝ) :
    (baseE lam e0 y) ^ 2 = e0 ^ 2 * Real.exp (pressureSlope lam * y) := by
  unfold baseE
  rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
  congr 2
  unfold pressureSlope
  ring

/--
@isnad1 id=eq.0h4v.s7.5ae14b186558 from=translated src=- shape=36eab059 vocab=f2b6067f
-/
theorem pressure_integral_formula (lam e0 y0 : ℝ) (c : Coeff) :
    (∫ y, (modifiedE lam e0 y0 c y) ^ 2 - (baseE lam e0 y) ^ 2) =
      e0 ^ 2 * Real.exp (pressureSlope lam * y0) *
        ∫ y, Real.exp (pressureSlope lam * y) * ((1 + relative c y) ^ 2 - 1) := by
  have hf : (fun y => (modifiedE lam e0 y0 c y) ^ 2 - (baseE lam e0 y) ^ 2) =
      (fun y => e0 ^ 2 * (Real.exp (pressureSlope lam * y) * ((1 + relative c (y - y0)) ^ 2 - 1))) := by
    funext y
    calc
      _ = (baseE lam e0 y) ^ 2 * ((1 + relative c (y - y0)) ^ 2 - 1) := by
        unfold modifiedE
        ring
      _ = _ := by rw [baseE_square]; ring
  rw [hf, integral_const_mul,
    weighted_translate_integral (pressureSlope lam) y0 (fun y => (1 + relative c y) ^ 2 - 1)]
  ring

/--
@isnad1 id=eq.0h1v.s4.70e5b3f0867d from=translated src=- shape=73728446 vocab=136077da
-/
theorem sqrt_exp_half (y : ℝ) : Real.sqrt (Real.exp y) = Real.exp (y / 2) := by
  apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _)).mpr
  rw [← Real.exp_add]
  congr 1
  ring

/--
@isnad1 id=eq.1h4v.s6.fba01e125cec from=translated src=- shape=b1641a93 vocab=b20fd217
-/
theorem angular_weight_formula (lam e0 X0 y : ℝ) (hX : 0 ≤ X0) :
    radiusX X0 y * baseH lam e0 X0 y =
      X0 * Real.sqrt (2 * X0) * e0 * Real.exp (angularSlope lam * y) := by
  have hs : Real.sqrt (2 * radiusX X0 y) = Real.sqrt (2 * X0) * Real.exp (y / 2) := by
    unfold radiusX
    rw [← mul_assoc, Real.sqrt_mul (by positivity), sqrt_exp_half]
  unfold baseH
  rw [hs]
  unfold radiusX baseE
  calc
    _ = X0 * Real.sqrt (2 * X0) * e0 *
        (Real.exp y * Real.exp (y / 2) * Real.exp ((-1 / 2 - lam) * y)) := by ring
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 2
      unfold angularSlope
      ring

/--
@isnad1 id=eq.1h5v.s7.a72bda453586 from=translated src=- shape=aa480d2a vocab=6f833f75
-/
theorem angular_integral_formula (lam e0 X0 y0 : ℝ) (c : Coeff) (hX : 0 ≤ X0) :
    (∫ y, radiusX X0 y * (modifiedH lam e0 X0 y0 c y - baseH lam e0 X0 y)) =
      angularScale lam e0 X0 y0 * ∫ y, Real.exp (angularSlope lam * y) * relative c y := by
  have hf : (fun y => radiusX X0 y * (modifiedH lam e0 X0 y0 c y - baseH lam e0 X0 y)) =
      (fun y => (X0 * Real.sqrt (2 * X0) * e0) *
        (Real.exp (angularSlope lam * y) * relative c (y - y0))) := by
    funext y
    calc
      _ = (radiusX X0 y * baseH lam e0 X0 y) * relative c (y - y0) := by
        unfold modifiedH modifiedE baseH
        ring
      _ = _ := by rw [angular_weight_formula lam e0 X0 y hX]; ring
  rw [hf, integral_const_mul, weighted_translate_integral]
  unfold angularScale
  ring

/--
@isnad1 id=lt.2h4v.s5.3340b8d9a063 from=translated src=- shape=68b584a0 vocab=8b63909e
-/
theorem angularScale_pos (lam e0 X0 y0 : ℝ) (he0 : 0 < e0) (hX : 0 < X0) :
    0 < angularScale lam e0 X0 y0 := by
  unfold angularScale
  exact mul_pos (mul_pos (mul_pos hX (Real.sqrt_pos.mpr (by positivity))) he0) (Real.exp_pos _)

/-- The pressure change is an integrable compactly supported difference. We do
not subtract divergent integrals of the pure exponential background over `ℝ`.
@isnad1 id=integrab.0h4v.s6.440381b76a5b from=translated src=- shape=b34b50aa vocab=b6b2ad8e
-/
theorem pressure_delta_integrable (lam e0 y0 : ℝ) (c : Coeff) :
    Integrable (fun y => (modifiedE lam e0 y0 c y) ^ 2 - (baseE lam e0 y) ^ 2) := by
  have hf : (fun y => (modifiedE lam e0 y0 c y) ^ 2 - (baseE lam e0 y) ^ 2) =
      (fun y => (modifiedE lam e0 y0 c y + baseE lam e0 y) *
        (modifiedE lam e0 y0 c y - baseE lam e0 y)) := by funext y; ring
  rw [hf]
  exact (((modifiedE_contDiff lam e0 y0 c).continuous.add (baseE_contDiff lam e0).continuous).mul
    ((modifiedE_contDiff lam e0 y0 c).continuous.sub (baseE_contDiff lam e0).continuous)).integrable_of_hasCompactSupport
      (modifiedE_sub_hasCompactSupport lam e0 y0 c).mul_left

/--
@isnad1 id=integrab.0h5v.s6.78d4a24d172a from=translated src=- shape=c4237df5 vocab=37d94eaf
-/
theorem angular_delta_integrable (lam e0 X0 y0 : ℝ) (c : Coeff) :
    Integrable (fun y => radiusX X0 y * (modifiedH lam e0 X0 y0 c y - baseH lam e0 X0 y)) := by
  have hf : (fun y => radiusX X0 y * (modifiedH lam e0 X0 y0 c y - baseH lam e0 X0 y)) =
      (fun y => (radiusX X0 y * Real.sqrt (2 * radiusX X0 y)) *
        (modifiedE lam e0 y0 c y - baseE lam e0 y)) := by
    funext y
    unfold modifiedH baseH
    ring
  rw [hf]
  have hX : Continuous (radiusX X0) := continuous_const.mul Real.continuous_exp
  have hw : Continuous (fun y => radiusX X0 y * Real.sqrt (2 * radiusX X0 y)) :=
    hX.mul (Real.continuous_sqrt.comp (continuous_const.mul hX))
  exact (hw.mul ((modifiedE_contDiff lam e0 y0 c).continuous.sub
    (baseE_contDiff lam e0).continuous)).integrable_of_hasCompactSupport
      (modifiedE_sub_hasCompactSupport lam e0 y0 c).mul_left

/--
@isnad1 id=eq.1h6v.s6.db9ee7a9de92 from=translated src=- shape=13a5d122 vocab=efc8300d
-/
theorem modifiedH_unchanged (lam e0 X0 y0 : ℝ) (c : Coeff) {y : ℝ}
    (hy : y ∉ Ioo (y0 - 1) (y0 + 3)) :
    modifiedH lam e0 X0 y0 c y = baseH lam e0 X0 y := by
  unfold modifiedH baseH
  rw [modifiedE_unchanged lam e0 y0 c hy]

namespace ResetBranch

variable {lam : ℝ} (B : ResetBranch lam)

/--
@isnad1 id=eq.1h5v.s6.51f02b3b5fc1 from=translated src=- shape=e84089c8 vocab=50fff60c
-/
theorem pressure_neutral (e0 y0 δ : ℝ) (hδ : δ ∈ Ioo (-B.radius) B.radius) :
    (∫ y, (modifiedE lam e0 y0 (B.coefficients δ) y) ^ 2 - (baseE lam e0 y) ^ 2) = 0 := by
  rw [pressure_integral_formula, B.pressure δ hδ, mul_zero]

/--
@isnad1 id=eq.2h6v.s6.6c4a1216a57a from=translated src=- shape=8fbcb669 vocab=2c6e6fdd
-/
theorem angular_change (e0 X0 y0 δ : ℝ) (hX : 0 ≤ X0)
    (hδ : δ ∈ Ioo (-B.radius) B.radius) :
    (∫ y, radiusX X0 y *
      (modifiedH lam e0 X0 y0 (B.coefficients δ) y - baseH lam e0 X0 y)) =
      angularScale lam e0 X0 y0 * δ := by
  rw [angular_integral_formula lam e0 X0 y0 (B.coefficients δ) hX, B.angular δ hδ]

/--
@isnad1 id=lt.3h6v.s6.91f5dd2dc3e5 from=translated src=- shape=1462faae vocab=0e0e2cdf
-/
theorem positive (hlam : 0 < lam) (e0 y0 δ y : ℝ) (he0 : 0 < e0)
    (hδ : δ ∈ Ioo (-B.radius) B.radius) :
    0 < modifiedE lam e0 y0 (B.coefficients δ) y := by
  apply mul_pos (baseE_pos lam e0 y he0)
  exact (positive_and_slope_of_small lam hlam (B.coefficients δ) (y - y0)
    (B.small_jets δ hδ (y - y0)).1 (B.small_jets δ hδ (y - y0)).2).1

/--
@isnad1 id=le.3h6v.s6.3a51a1afbf67 from=translated src=- shape=bcc88eb8 vocab=8d423eff
-/
theorem logSlope_le (hlam : 0 < lam) (e0 y0 δ y : ℝ) (he0 : 0 < e0)
    (hδ : δ ∈ Ioo (-B.radius) B.radius) :
    logSlope (modifiedE lam e0 y0 (B.coefficients δ)) y ≤ -lam / 2 := by
  have hp := positive_and_slope_of_small lam hlam (B.coefficients δ) (y - y0)
    (B.small_jets δ hδ (y - y0)).1 (B.small_jets δ hδ (y - y0)).2
  rw [modifiedE_logSlope lam e0 y0 (B.coefficients δ) y he0.ne' hp.1.ne']
  exact hp.2

/-- Any desired angular endpoint moment is reached when its normalized debt
lies in the constructed common small interval.
@isnad1 id=eq.3h7v.s7.5e377b3f62d1 from=translated src=- shape=a0320b4c vocab=061dd385
-/
theorem exact_target (e0 X0 y0 Iold Itarget : ℝ) (he0 : 0 < e0) (hX : 0 < X0)
    (hδ : (Itarget - Iold) / angularScale lam e0 X0 y0 ∈ Ioo (-B.radius) B.radius) :
    Iold + (∫ y, radiusX X0 y *
      (modifiedH lam e0 X0 y0
        (B.coefficients ((Itarget - Iold) / angularScale lam e0 X0 y0)) y -
          baseH lam e0 X0 y)) = Itarget := by
  rw [B.angular_change e0 X0 y0 _ hX.le hδ]
  have hs := (angularScale_pos lam e0 X0 y0 he0 hX).ne'
  field_simp
  ring

end ResetBranch

/-! ## Finite-interval moments, including an arbitrary earlier prefix -/

/--
@isnad1 id=continuo.0h1v.s4.2123c24d0187 from=translated src=- shape=f736e2c1 vocab=110b3dac
-/
theorem radiusX_continuous (X0 : ℝ) : Continuous (radiusX X0) :=
  continuous_const.mul Real.continuous_exp

/--
@isnad1 id=continuo.0h3v.s4.7102655d03ef from=translated src=- shape=53906041 vocab=a71edebb
-/
theorem baseH_continuous (lam e0 X0 : ℝ) : Continuous (baseH lam e0 X0) :=
  (Real.continuous_sqrt.comp (continuous_const.mul (radiusX_continuous X0))).mul
    (baseE_contDiff lam e0).continuous

/--
@isnad1 id=continuo.0h5v.s4.d8bde7548c67 from=translated src=- shape=bc832452 vocab=55716049
-/
theorem modifiedH_continuous (lam e0 X0 y0 : ℝ) (c : Coeff) :
    Continuous (modifiedH lam e0 X0 y0 c) :=
  (Real.continuous_sqrt.comp (continuous_const.mul (radiusX_continuous X0))).mul
    (modifiedE_contDiff lam e0 y0 c).continuous

/--
@isnad1 id=not.3h4v.s6.1296e5b26168 from=translated src=- shape=61c9995f vocab=043261ae
-/
theorem outside_window {a b y0 y : ℝ} (ha : a ≤ y0 - 1) (hb : y0 + 3 ≤ b)
    (hy : y ∉ Icc a b) : y ∉ Ioo (y0 - 1) (y0 + 3) := by
  intro h
  exact hy ⟨ha.trans h.1.le, h.2.le.trans hb⟩

/--
@isnad1 id=eq.3h7v.s7.c2bc3a07e795 from=translated src=- shape=74f1b2e2 vocab=ffde65e5
-/
theorem angular_interval_change (lam e0 X0 y0 a b : ℝ) (c : Coeff)
    (hX : 0 ≤ X0) (ha : a ≤ y0 - 1) (hb : y0 + 3 ≤ b) :
    (∫ y in Icc a b, radiusX X0 y * modifiedH lam e0 X0 y0 c y) -
      (∫ y in Icc a b, radiusX X0 y * baseH lam e0 X0 y) =
      angularScale lam e0 X0 y0 * ∫ y, Real.exp (angularSlope lam * y) * relative c y := by
  have hm : IntegrableOn (fun y => radiusX X0 y * modifiedH lam e0 X0 y0 c y) (Icc a b) :=
    ((radiusX_continuous X0).mul (modifiedH_continuous lam e0 X0 y0 c)).continuousOn.integrableOn_Icc
  have he : IntegrableOn (fun y => radiusX X0 y * baseH lam e0 X0 y) (Icc a b) :=
    ((radiusX_continuous X0).mul (baseH_continuous lam e0 X0)).continuousOn.integrableOn_Icc
  rw [← integral_sub hm he]
  have hi : (fun y => radiusX X0 y * modifiedH lam e0 X0 y0 c y -
      radiusX X0 y * baseH lam e0 X0 y) =
      (fun y => radiusX X0 y * (modifiedH lam e0 X0 y0 c y - baseH lam e0 X0 y)) := by
    funext y
    ring
  rw [hi, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact angular_integral_formula lam e0 X0 y0 c hX
  · intro y hy
    rw [modifiedH_unchanged lam e0 X0 y0 c (outside_window ha hb hy), sub_self, mul_zero]

/--
@isnad1 id=eq.2h6v.s8.45b1842bee68 from=translated src=- shape=a559fd2d vocab=ddf892c5
-/
theorem pressure_interval_change (lam e0 y0 a b : ℝ) (c : Coeff)
    (ha : a ≤ y0 - 1) (hb : y0 + 3 ≤ b) :
    (∫ y in Icc a b, (modifiedE lam e0 y0 c y) ^ 2) -
      (∫ y in Icc a b, (baseE lam e0 y) ^ 2) =
      e0 ^ 2 * Real.exp (pressureSlope lam * y0) *
        ∫ y, Real.exp (pressureSlope lam * y) * ((1 + relative c y) ^ 2 - 1) := by
  have hm : IntegrableOn (fun y => (modifiedE lam e0 y0 c y) ^ 2) (Icc a b) :=
    ((modifiedE_contDiff lam e0 y0 c).continuous.pow 2).continuousOn.integrableOn_Icc
  have he : IntegrableOn (fun y => (baseE lam e0 y) ^ 2) (Icc a b) :=
    ((baseE_contDiff lam e0).continuous.pow 2).continuousOn.integrableOn_Icc
  rw [← integral_sub hm he, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact pressure_integral_formula lam e0 y0 c
  · intro y hy
    rw [modifiedE_unchanged lam e0 y0 c (outside_window ha hb hy), sub_self]

/--
@isnad1 id=eq.3h7v.s7.8b1ab79961b2 from=translated src=- shape=d48bc846 vocab=5b005c1f
-/
theorem ResetBranch.pressure_interval_neutral {lam : ℝ} (B : ResetBranch lam)
    (e0 y0 a b δ : ℝ) (ha : a ≤ y0 - 1) (hb : y0 + 3 ≤ b)
    (hδ : δ ∈ Ioo (-B.radius) B.radius) :
    (∫ y in Icc a b, (modifiedE lam e0 y0 (B.coefficients δ) y) ^ 2) =
      ∫ y in Icc a b, (baseE lam e0 y) ^ 2 := by
  apply sub_eq_zero.mp
  rw [pressure_interval_change lam e0 y0 a b (B.coefficients δ) ha hb, B.pressure δ hδ, mul_zero]

def prefixI (lam e0 X0 a b Iprior : ℝ) : ℝ :=
  Iprior + ∫ y in Icc a b, radiusX X0 y * baseH lam e0 X0 y

/--
@isnad1 id=eq.5h9v.s7.7e8fcd425fcd from=translated src=- shape=2d30d038 vocab=d2e47534
-/
theorem ResetBranch.exact_endpoint_moment {lam : ℝ} (B : ResetBranch lam)
    (e0 X0 y0 a b Iprior Itarget : ℝ) (he0 : 0 < e0) (hX : 0 < X0)
    (ha : a ≤ y0 - 1) (hb : y0 + 3 ≤ b)
    (hδ : (Itarget - prefixI lam e0 X0 a b Iprior) / angularScale lam e0 X0 y0 ∈
      Ioo (-B.radius) B.radius) :
    Iprior + (∫ y in Icc a b, radiusX X0 y * modifiedH lam e0 X0 y0
      (B.coefficients ((Itarget - prefixI lam e0 X0 a b Iprior) / angularScale lam e0 X0 y0)) y) =
        Itarget := by
  let δ := (Itarget - prefixI lam e0 X0 a b Iprior) / angularScale lam e0 X0 y0
  have hi := angular_interval_change lam e0 X0 y0 a b (B.coefficients δ) hX.le ha hb
  rw [B.angular δ hδ] at hi
  have hs : angularScale lam e0 X0 y0 ≠ 0 := (angularScale_pos lam e0 X0 y0 he0 hX).ne'
  have hd : angularScale lam e0 X0 y0 * δ = Itarget - prefixI lam e0 X0 a b Iprior := by
    dsimp [δ]
    field_simp
  rw [hd] at hi
  dsimp [prefixI] at hi
  linarith

/-! ## Smooth dependence on the angular parameter -/

/--
@isnad1 id=contdiff.0h0v.s7.29642976ca4a from=translated src=- shape=399bea5e vocab=86015520
-/
theorem relative_joint_contDiff :
    ContDiff ℝ ∞ (fun z : Coeff × ℝ => relative z.1 z.2) := by
  have h0 : ContDiff ℝ ∞ (fun z : Coeff × ℝ => z.1 0) :=
    contDiff_pi.mp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Coeff × ℝ → Coeff)) 0
  have h1 : ContDiff ℝ ∞ (fun z : Coeff × ℝ => z.1 1) :=
    contDiff_pi.mp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Coeff × ℝ → Coeff)) 1
  exact (h0.mul ((bump_contDiff 0).comp contDiff_snd)).add
    (h1.mul ((bump_contDiff 1).comp contDiff_snd))

end NavierStokes.AngularMomentReset
