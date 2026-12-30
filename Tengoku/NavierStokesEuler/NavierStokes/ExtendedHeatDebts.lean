import Tengoku.NavierStokesEuler.NavierStokes.HeatProfileExtension
import Tengoku.NavierStokesEuler.NavierStokes.ParametricTerminalCompensation

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Literal heat debts on an open physical parameter domain

Negative diffusion uses the constructed smooth heat-profile extension. The
three debts remain the actual improper integrals of the edited outgoing
profile. All differentiated kernels and their integrable majorants are
derived from that extension.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NavierStokes.ExtendedHeatDebts

open HeatTailEdit OutgoingTail
open ParametricHeatTail (jetProduct jetProduct_nonneg jetProduct_continuousOn
  jetProduct_bound tailWeight tailDecay tailSize tailSize_nonneg tailWeight_continuousOn
  tailWeight_bound diffusion diffusion_contDiff diffusion_hasDerivAt)

/-! ## Dominated derivative chains on the entire real parameter line -/

section IntegralChain

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {J : ℕ → ℝ → α → ℝ}

noncomputable def ChainDominated (J : ℕ → ℝ → α → ℝ) (μ : Measure α) : Prop :=
  ∀ n L, 0 < L → ∃ b : α → ℝ, Integrable b μ ∧
    ∀ᵐ t ∂μ, ∀ ν : ℝ, |ν| ≤ L → ‖J n ν t‖ ≤ b t

variable
  (hJ : ∀ᵐ t ∂μ, ∀ n ν, HasDerivAt (fun u => J n u t) (J (n + 1) ν t) ν)
  (hm : ∀ n ν, AEStronglyMeasurable (J n ν) μ)
  (hb : ChainDominated J μ)

include hm hb

/--
@isnad1 id=integrab.2h5v.s6.492900deafd2 from=translated src=- shape=3fb2949f vocab=4b4cc8f5
-/
theorem chain_integrable (n : ℕ) (ν : ℝ) : Integrable (J n ν) μ := by
  obtain ⟨b, hi, hbound⟩ := hb n (|ν| + 1) (by positivity)
  exact hi.mono' (hm n ν) (hbound.mono fun t ht => ht ν (by linarith))

include hJ

/--
@isnad1 id=hasderiv.3h5v.s7.b7494839eba1 from=translated src=- shape=33bbec8c vocab=696ae78a
-/
theorem integral_chain_hasDerivAt (n : ℕ) (ν : ℝ) :
    HasDerivAt (fun u => ∫ t, J n u t ∂μ) (∫ t, J (n + 1) ν t ∂μ) ν := by
  obtain ⟨b, hi, hbound⟩ := hb (n + 1) (|ν| + 1) (by positivity)
  have hball {u : ℝ} (hu : u ∈ Metric.ball ν 1) : |u| ≤ |ν| + 1 := by
    have hdist : |u - ν| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hu
    calc
      |u| = |(u - ν) + ν| := by congr 1; ring
      _ ≤ |u - ν| + |ν| := abs_add_le _ _
      _ ≤ |ν| + 1 := by linarith
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u t => J n u t) (F' := fun u t => J (n + 1) u t)
    (bound := b) (μ := μ) (Metric.ball_mem_nhds ν (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall (hm n)) (chain_integrable hm hb n ν) (hm (n + 1) ν)
    (hbound.mono fun t ht u hu => ht u (hball hu)) hi
    (hJ.mono fun t ht u _ => ht n u)).2

/--
@isnad1 id=eq.3h5v.s7.359c8167ddbe from=translated src=- shape=2d66ac89 vocab=875bae10
-/
theorem iteratedDeriv_integral_chain (n : ℕ) (ν : ℝ) :
    iteratedDeriv n (fun u => ∫ t, J 0 u t ∂μ) ν = ∫ t, J n ν t ∂μ := by
  induction n generalizing ν with
  | zero => rfl
  | succ n ih =>
      rw [iteratedDeriv_succ, funext ih]
      exact (integral_chain_hasDerivAt hJ hm hb n ν).deriv

/--
@isnad1 id=contdiff.3h3v.s7.b6a45d8f74bc from=translated src=- shape=73d0c244 vocab=c770a0d5
-/
theorem contDiff_integral_chain : ContDiff ℝ ∞ (fun u => ∫ t, J 0 u t ∂μ) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [funext (iteratedDeriv_integral_chain hJ hm hb n)]
  exact fun ν => (integral_chain_hasDerivAt hJ hm hb n ν).differentiableAt

end IntegralChain

/-! ## The actual extended edit and all its diffusion derivatives -/

noncomputable def correction (h K ν X : ℝ) : ℝ :=
  switch K X * (HeatProfileExtension.scaledProfile (1 + h) X ν - 1)

noncomputable def multiplier (h ν K X : ℝ) : ℝ := 1 + correction h K ν X

noncomputable def edit (E : ℝ → ℝ) (h ν K X : ℝ) : ℝ := E X * multiplier h ν K X

noncomputable def change (E : ℝ → ℝ) (h ν K X : ℝ) : ℝ := edit E h ν K X - E X

noncomputable def squareChange (E : ℝ → ℝ) (h ν K X : ℝ) : ℝ :=
  edit E h ν K X ^ 2 - E X ^ 2

noncomputable def correctionJet (h K : ℝ) (n : ℕ) (ν X : ℝ) : ℝ :=
  iteratedDeriv n (fun u => correction h K u X) ν

noncomputable def correctionBound (h L : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 2 * HeatProfileExtension.derivativeBound (1 + h) 1 * L
  else 2 ^ n * HeatProfileExtension.derivativeBound (1 + h) n

/--
@isnad1 id=eq.0h2v.s5.5f2499d7b3bf from=translated src=- shape=844cea2b vocab=0117d323
-/
theorem correctionBound_zero (h L : ℝ) :
    correctionBound h L 0 = 2 * HeatProfileExtension.derivativeBound (1 + h) 1 * L := by
  simp only [correctionBound, ↓reduceIte]

/--
@isnad1 id=eq.0h3v.s6.1e4ad7a36326 from=translated src=- shape=d8046415 vocab=ae136ceb
-/
theorem correctionBound_succ (h L : ℝ) (n : ℕ) :
    correctionBound h L (n + 1) =
      2 ^ (n + 1) * HeatProfileExtension.derivativeBound (1 + h) (n + 1) := by
  simp only [correctionBound, Nat.add_one_ne_zero, ite_false]

/--
@isnad1 id=eq.0h4v.s4.eaa59b6b6e37 from=translated src=- shape=1ce241a7 vocab=a566490b
-/
theorem correctionJet_zero (h K ν X : ℝ) : correctionJet h K 0 ν X = correction h K ν X := rfl

/--
@isnad1 id=le.1h3v.s4.eacbc983f9c7 from=translated src=- shape=a6371c91 vocab=39732b6b
-/
theorem correctionBound_nonneg (h : ℝ) {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    0 ≤ correctionBound h L n := by
  cases n with
  | zero =>
      rw [correctionBound_zero]
      exact mul_nonneg (mul_nonneg (by norm_num)
        (HeatProfileExtension.derivativeBound_nonneg _ _)) hL
  | succ n =>
      rw [correctionBound_succ]
      exact mul_nonneg (by positivity) (HeatProfileExtension.derivativeBound_nonneg _ _)

noncomputable def squareCorrectionJet (h K : ℝ) (n : ℕ) (ν X : ℝ) : ℝ :=
  2 * correctionJet h K n ν X +
    jetProduct (fun i => correctionJet h K i ν X) (fun i => correctionJet h K i ν X) n

noncomputable def squareCorrectionBound (h L : ℝ) (n : ℕ) : ℝ :=
  2 * correctionBound h L n + jetProduct (correctionBound h L) (correctionBound h L) n

/--
@isnad1 id=eq.0h4v.s5.2cd355c2e717 from=translated src=- shape=69c39111 vocab=dbf1ae77
-/
theorem squareCorrectionJet_zero (h K ν X : ℝ) :
    squareCorrectionJet h K 0 ν X = multiplier h ν K X ^ 2 - 1 := by
  simp only [squareCorrectionJet, jetProduct, correctionJet_zero, multiplier]
  ring

/--
@isnad1 id=le.1h3v.s4.c2124117caee from=translated src=- shape=a6371c91 vocab=5463aef5
-/
theorem squareCorrectionBound_nonneg (h : ℝ) {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    0 ≤ squareCorrectionBound h L n :=
  add_nonneg (mul_nonneg (by norm_num) (correctionBound_nonneg h hL n))
    (jetProduct_nonneg (correctionBound_nonneg h hL) (correctionBound_nonneg h hL) n)

noncomputable def editJet (square : Bool) (h K : ℝ) (n : ℕ) (ν X : ℝ) : ℝ :=
  if square then squareCorrectionJet h K n ν X else correctionJet h K n ν X

noncomputable def editBound (square : Bool) (h L : ℝ) (n : ℕ) : ℝ :=
  if square then squareCorrectionBound h L n else correctionBound h L n

/--
@isnad1 id=le.1h4v.s5.a1ce0f2425d1 from=translated src=- shape=9541829b vocab=2d495f87
-/
theorem editBound_nonneg (square : Bool) (h : ℝ) {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    0 ≤ editBound square h L n := by
  cases square
  · exact correctionBound_nonneg h hL n
  · exact squareCorrectionBound_nonneg h hL n

/-! ## Literal weighted improper integrals -/

noncomputable def weightedJet (W : ℝ → ℝ) (square : Bool) (h K q : ℝ)
    (n : ℕ) (ν X : ℝ) : ℝ := X ^ q * W X * editJet square h K n ν X

noncomputable def weightedDebtJet (W : ℝ → ℝ) (square : Bool) (h K q : ℝ)
    (n : ℕ) (ν : ℝ) : ℝ := ∫ X in Ioi K, weightedJet W square h K q n ν X

section Weighted

variable {W : ℝ → ℝ} {h K p q B : ℝ}
  (hh : 0 < h) (hK : 1 ≤ K) (hW : ContinuousOn W (Ioi K))
  (hB : 0 ≤ B) (hweight : ∀ X ∈ Ioi K, |W X| ≤ B * (X / K) ^ p)
  (hpq : p + q < 0)

include hh

include hK hW

include hB hweight

include hpq

end Weighted

/-! ## Specialization to the actual outgoing profile -/

noncomputable def nuDebtJet (d : TailData) (K : ℝ) (square : Bool) (q : ℝ)
    (n : ℕ) (ν : ℝ) : ℝ := weightedDebtJet (tailWeight d K square) square d.h K q n ν

noncomputable def nuConstant (d : TailData) (L : ℝ) (square : Bool) (q : ℝ) (n : ℕ) : ℝ :=
  tailSize d square * editBound square d.h L n / (-tailDecay d square - q)

/--
@isnad1 id=le.2h5v.s5.81f5f6e6307b from=translated src=- shape=cea61b83 vocab=3def7a93
-/
theorem nuConstant_nonneg (d : TailData) {L : ℝ} (hL : 0 ≤ L) (square : Bool) {q : ℝ}
    (hq : tailDecay d square + q < 0) (n : ℕ) : 0 ≤ nuConstant d L square q n := by
  exact div_nonneg (mul_nonneg (tailSize_nonneg d square)
    (editBound_nonneg square d.h hL n)) (by linarith)

/-- The literal extended outgoing edit.-/
noncomputable def physicalEdit (d : TailData) (K η X : ℝ) : ℝ :=
  edit (outgoingProfile d K η) d.h (diffusion η) K X

noncomputable def physicalPressure (d : TailData) (K η : ℝ) : ℝ :=
  ∫ X in Ioi K, squareChange (outgoingProfile d K η) d.h (diffusion η) K X / X

noncomputable def physicalEnergy (d : TailData) (K η : ℝ) : ℝ :=
  ∫ X in Ioi K, squareChange (outgoingProfile d K η) d.h (diffusion η) K X

noncomputable def physicalAngular (d : TailData) (K η : ℝ) : ℝ :=
  ∫ X in Ioi K, Real.sqrt (2 * X) * change (outgoingProfile d K η) d.h (diffusion η) K X

/--
@isnad1 id=eq.1h3v.s5.ca8821a2dbb8 from=translated src=- shape=abfe68b3 vocab=024351dc
-/
theorem physicalPressure_eq (d : TailData) {K : ℝ} (hK : 0 < K) (η : ℝ) :
    physicalPressure d K η = nuDebtJet d K true (-1) 0 (diffusion η) := by
  unfold physicalPressure nuDebtJet weightedDebtJet
  apply setIntegral_congr_fun measurableSet_Ioi
  intro X hX
  simp only [weightedJet, tailWeight, editJet, ite_true]
  rw [squareCorrectionJet_zero]
  unfold squareChange edit
  rw [outgoingProfile_eq_powerTail d hK hX.le η, Real.rpow_neg_one]
  ring

/--
@isnad1 id=eq.1h3v.s5.f163a8264b3f from=translated src=- shape=1e0f7914 vocab=49a76760
-/
theorem physicalEnergy_eq (d : TailData) {K : ℝ} (hK : 0 < K) (η : ℝ) :
    physicalEnergy d K η = nuDebtJet d K true 0 0 (diffusion η) := by
  unfold physicalEnergy nuDebtJet weightedDebtJet
  apply setIntegral_congr_fun measurableSet_Ioi
  intro X hX
  simp only [weightedJet, tailWeight, editJet, ite_true]
  rw [squareCorrectionJet_zero, Real.rpow_zero]
  unfold squareChange edit
  rw [outgoingProfile_eq_powerTail d hK hX.le η]
  ring

/--
@isnad1 id=eq.1h3v.s6.646995806400 from=translated src=- shape=027373ca vocab=6f70e724
-/
theorem physicalAngular_eq (d : TailData) {K : ℝ} (hK : 0 < K) (η : ℝ) :
    physicalAngular d K η = Real.sqrt 2 * nuDebtJet d K false (1 / 2) 0 (diffusion η) := by
  unfold physicalAngular nuDebtJet weightedDebtJet
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro X hX
  simp only [weightedJet, tailWeight, editJet, Bool.false_eq_true, ite_false, correctionJet_zero]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [Real.sqrt_eq_rpow]
  unfold change edit multiplier
  rw [outgoingProfile_eq_powerTail d hK hX.le η]
  ring

/--
@isnad1 id=eq.2h4v.s5.423d80317353 from=translated src=- shape=5f46cfaf vocab=b9e37b96
-/
theorem multiplier_eq_original (h : ℝ) {ν K X : ℝ} (hν : 0 ≤ ν) (hX : 0 < X) :
    multiplier h ν K X = HeatTailEdit.multiplier h ν K X := by
  unfold multiplier correction
  rw [HeatProfileExtension.scaledProfile_eq_profile (1 + h) hX hν]
  rfl

/--
@isnad1 id=eq.2h5v.s5.dcf4383e33dc from=translated src=- shape=0db76c7d vocab=4f1b18ee
-/
theorem edit_eq_original (E : ℝ → ℝ) (h : ℝ) {ν K X : ℝ} (hν : 0 ≤ ν) (hX : 0 < X) :
    edit E h ν K X = HeatTailEdit.edit E h ν K X := by
  rw [edit, multiplier_eq_original h hν hX]
  rfl

/--
@isnad1 id=eq.2h3v.s5.d650e446c447 from=translated src=- shape=a7a237e9 vocab=705abd62
-/
theorem physicalPressure_eq_original (d : TailData) {K η : ℝ} (hK : 0 < K)
    (hη : η ∈ Icc (-1 : ℝ) 1) :
    physicalPressure d K η = ParametricHeatTail.physicalPressure d K η := by
  unfold physicalPressure ParametricHeatTail.physicalPressure pressureDebt
  apply setIntegral_congr_fun measurableSet_Ioi
  intro X hX
  unfold squareChange HeatTailEdit.squareChange
  dsimp only
  rw [edit_eq_original _ _ (ParametricHeatTail.diffusion_mem hη).1 (hK.trans hX)]

/--
@isnad1 id=eq.2h3v.s5.6558fc5191d8 from=translated src=- shape=a7a237e9 vocab=174add4f
-/
theorem physicalEnergy_eq_original (d : TailData) {K η : ℝ} (hK : 0 < K)
    (hη : η ∈ Icc (-1 : ℝ) 1) :
    physicalEnergy d K η = ParametricHeatTail.physicalEnergy d K η := by
  unfold physicalEnergy ParametricHeatTail.physicalEnergy energyDebt
  apply setIntegral_congr_fun measurableSet_Ioi
  intro X hX
  unfold squareChange HeatTailEdit.squareChange
  rw [edit_eq_original _ _ (ParametricHeatTail.diffusion_mem hη).1 (hK.trans hX)]

/--
@isnad1 id=eq.2h3v.s5.55039e6439b8 from=translated src=- shape=a7a237e9 vocab=334b3a36
-/
theorem physicalAngular_eq_original (d : TailData) {K η : ℝ} (hK : 0 < K)
    (hη : η ∈ Icc (-1 : ℝ) 1) :
    physicalAngular d K η = ParametricHeatTail.physicalAngular d K η := by
  unfold physicalAngular ParametricHeatTail.physicalAngular angularDebt
  apply setIntegral_congr_fun measurableSet_Ioi
  intro X hX
  unfold change HeatTailEdit.change
  dsimp only
  rw [edit_eq_original _ _ (ParametricHeatTail.diffusion_mem hη).1 (hK.trans hX)]

/-! ## Exact radius rescaling and joint smoothness -/

/--
@isnad1 id=eq.1h4v.s5.3e08acee5d2b from=translated src=- shape=5ae905ce vocab=332e3ddc
-/
theorem correction_scale (h ν : ℝ) {K : ℝ} (hK : K ≠ 0) (X : ℝ) :
    correction h K ν (K * X) = correction h 1 (ν / K) X := by
  unfold correction switch HeatProfileExtension.scaledProfile
  simp only [mul_div_cancel_left₀ X hK, div_one]
  congr 2
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring_nf

/--
@isnad1 id=eq.1h4v.s5.05f98eb06dbb from=translated src=- shape=55d253bf vocab=68b1549e
-/
theorem tailWeight_scale (d : TailData) {K : ℝ} (hK : K ≠ 0) (square : Bool) (X : ℝ) :
    tailWeight d K square (K * X) = tailWeight d 1 square X := by
  cases square <;> simp only [tailWeight, Bool.false_eq_true, ite_false, ite_true,
    powerTail, mul_div_cancel_left₀ X hK, div_one]

/--
@isnad1 id=eq.1h5v.s6.121b6a8b188d from=translated src=- shape=9904ffc2 vocab=e50d9afd
-/
theorem editJet_scale_zero (h ν : ℝ) {K : ℝ} (hK : K ≠ 0) (square : Bool) (X : ℝ) :
    editJet square h K 0 ν (K * X) = editJet square h 1 0 (ν / K) X := by
  cases square
  · exact correction_scale h ν hK X
  · simp only [editJet, ite_true, squareCorrectionJet_zero, multiplier, correction_scale h ν hK X]

/--
@isnad1 id=eq.2h6v.s6.572ad0a5825a from=translated src=- shape=248b49bd vocab=959635bb
-/
theorem weightedJet_scale_zero (d : TailData) {K : ℝ} (hK : 0 < K)
    (square : Bool) (q ν : ℝ) {X : ℝ} (hX : 0 ≤ X) :
    weightedJet (tailWeight d K square) square d.h K q 0 ν (K * X) =
      K ^ q * weightedJet (tailWeight d 1 square) square d.h 1 q 0 (ν / K) X := by
  unfold weightedJet
  rw [Real.mul_rpow hK.le hX, tailWeight_scale d hK.ne', editJet_scale_zero d.h ν hK.ne']
  ring

/-- A genuine change of variables in the improper integral gives all radius
dependence through an explicit power and the rescaled diffusion.
@isnad1 id=eq.1h5v.s6.06b4c5e14e70 from=translated src=- shape=231a004e vocab=6a227e6c
-/
theorem nuDebt_scale (d : TailData) {K : ℝ} (hK : 0 < K)
    (square : Bool) (q ν : ℝ) :
    nuDebtJet d K square q 0 ν = K ^ (q + 1) * nuDebtJet d 1 square q 0 (ν / K) := by
  let g : ℝ → ℝ := weightedJet (tailWeight d K square) square d.h K q 0 ν
  have hcv := integral_comp_mul_left_Ioi g 1 hK
  simp only [mul_one, smul_eq_mul] at hcv
  have hcv' : nuDebtJet d K square q 0 ν = K * ∫ X in Ioi 1, g (K * X) := by
    rw [hcv, ← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul]
    rfl
  rw [hcv']
  have heq : (∫ X in Ioi (1 : ℝ), g (K * X)) =
      K ^ q * nuDebtJet d 1 square q 0 (ν / K) := by
    unfold nuDebtJet weightedDebtJet
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro X hX
    exact weightedJet_scale_zero d hK square q ν (zero_le_one.trans hX.le)
  rw [heq, Real.rpow_add_one hK.ne']
  ring

noncomputable def etaDebt (d : TailData) (K : ℝ) (square : Bool) (q η : ℝ) : ℝ :=
  nuDebtJet d K square q 0 (diffusion η)

/-! ## Uniform estimates on a fixed enlarged physical band -/

noncomputable def enlargedBand : Set ℝ := Icc (-(3 / 2 : ℝ)) (3 / 2)

/--
@isnad1 id=le.0h0v.s4.0552925ccefb from=translated src=- shape=f28376f0 vocab=eef21719
-/
theorem physicalBand_subset_enlargedBand : Icc (-1 : ℝ) 1 ⊆ enlargedBand := by
  intro η hη
  change -(3 / 2 : ℝ) ≤ η ∧ η ≤ 3 / 2
  constructor <;> linarith [hη.1, hη.2]

/--
@isnad1 id=le.1h1v.s4.9c48c1f588c7 from=translated src=- shape=831536d9 vocab=99e5967b
-/
theorem enlargedBand_diffusion_bound {η : ℝ} (hη : η ∈ enlargedBand) : |diffusion η| ≤ 3 := by
  have hη' : -(3 / 2 : ℝ) ≤ η ∧ η ≤ 3 / 2 := hη
  have hp : 0 ≤ (3 / 2 - η) * (3 / 2 + η) :=
    mul_nonneg (by linarith) (by linarith)
  rw [abs_le]
  dsimp [diffusion]
  constructor <;> nlinarith [sq_nonneg η]

/--
@isnad1 id=le.2h2v.s7.4bca13129d92 from=translated src=- shape=297009d7 vocab=1466c725
-/
theorem enlargedBand_diffusion_derivative_bound {η : ℝ} (hη : η ∈ enlargedBand)
    (n : ℕ) (hn : 1 ≤ n) : ‖iteratedFDeriv ℝ n diffusion η‖ ≤ (3 : ℝ) ^ n := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hη' : -(3 / 2 : ℝ) ≤ η ∧ η ≤ 3 / 2 := hη
  rcases n with _ | n
  · omega
  rcases n with _ | n
  · rw [iteratedDeriv_one, ParametricHeatTail.diffusion_deriv, Real.norm_eq_abs]
    norm_num only [Nat.zero_add, pow_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases n with _ | n
  · rw [ParametricHeatTail.diffusion_second]
    norm_num
  · rw [show n + 1 + 1 + 1 = n + 3 by omega, ParametricHeatTail.diffusion_higher]
    simp only [norm_zero]
    positivity

noncomputable def etaConstant (d : TailData) (square : Bool) (q : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * (∑ i ∈ Finset.range (n + 1), nuConstant d 3 square q i) * 3 ^ n

/--
@isnad1 id=le.1h4v.s5.83ee30966d9f from=translated src=- shape=c0bb0f88 vocab=c3c71f1c
-/
theorem etaConstant_nonneg (d : TailData) (square : Bool) {q : ℝ}
    (hq : tailDecay d square + q < 0) (n : ℕ) : 0 ≤ etaConstant d square q n := by
  unfold etaConstant
  exact mul_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => nuConstant_nonneg d (by norm_num) square hq i)) (by positivity)

noncomputable def physicalDebt (d : TailData) (K η : ℝ) : TerminalCompensation.Coeff :=
  ![physicalPressure d K η, physicalEnergy d K η, physicalAngular d K η]

noncomputable def normalizedDebt (d : TailData) (K η : ℝ) : TerminalCompensation.Coeff :=
  TerminalCompensation.scaledDebt K (physicalDebt d K η)

/-! ## Every actual physical-parameter derivative passes under the integral -/

/--
@isnad1 id=contdiff.1h3v.s7.d683c730b1c1 from=translated src=- shape=b4018e4b vocab=cc7fdae4
-/
theorem partial_iteratedDeriv_contDiffOn {F : ℝ × ℝ → ℝ} {K : ℝ}
    (hF : ContDiffOn ℝ ∞ F ((univ : Set ℝ) ×ˢ Ioi K)) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => iteratedDeriv n (fun η => F (η, p.2)) p.1)
      ((univ : Set ℝ) ×ˢ Ioi K) := by
  induction n with
  | zero => exact hF
  | succ n ih =>
      intro p hp
      have hc := ih.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds hp)
      have hf : ContDiffAt ℝ ∞
          (Function.uncurry (fun q : ℝ × ℝ => fun η : ℝ =>
            iteratedDeriv n (fun u => F (u, q.2)) η)) (p, p.1) :=
        hc.comp (p, p.1) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
      have hd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
          fderiv ℝ (fun η => iteratedDeriv n (fun u => F (u, q.2)) η) q.1) p :=
        hf.fderiv (g := fun q : ℝ × ℝ => q.1) contDiffAt_fst (by simp)
      have hda : ContDiffAt ℝ ∞
          (fun q : ℝ × ℝ => deriv (fun η => iteratedDeriv n (fun u => F (u, q.2)) η) q.1) p :=
        hd.clm_apply contDiffAt_const
      simpa only [iteratedDeriv_succ] using hda.contDiffWithinAt

noncomputable def etaIntegrandJet (d : TailData) (K : ℝ) (square : Bool) (q : ℝ)
    (n : ℕ) (η X : ℝ) : ℝ :=
  iteratedDeriv n (fun θ => weightedJet (tailWeight d K square) square d.h K q 0 (diffusion θ) X) η

/--
@isnad1 id=le.1h2v.s5.226a61af1e8e from=translated src=- shape=8ed6fc5c vocab=2097e987
-/
theorem diffusion_abs_bound {L η : ℝ} (hη : |η| ≤ L) : |diffusion η| ≤ 1 + L ^ 2 := by
  have hp : 0 ≤ (L - η) * (L + η) :=
    mul_nonneg (by linarith [(abs_le.mp hη).2]) (by linarith [(abs_le.mp hη).1])
  rw [abs_le]
  dsimp [diffusion]
  constructor <;> nlinarith [sq_nonneg η, sq_nonneg L]

/--
@isnad1 id=le.3h3v.s8.d65e5fcd700c from=translated src=- shape=35ec04cf vocab=2bca3068
-/
theorem diffusion_iterated_bound {L η : ℝ} (hL : 0 ≤ L) (hη : |η| ≤ L)
    (n : ℕ) (hn : 1 ≤ n) : ‖iteratedFDeriv ℝ n diffusion η‖ ≤ (2 * (L + 1)) ^ n := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  rcases n with _ | n
  · omega
  rcases n with _ | n
  · rw [iteratedDeriv_one, ParametricHeatTail.diffusion_deriv, Real.norm_eq_abs]
    norm_num only [Nat.zero_add, pow_one]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hη).2], by linarith [(abs_le.mp hη).1]⟩
  rcases n with _ | n
  · rw [ParametricHeatTail.diffusion_second]
    norm_num
    nlinarith
  · rw [show n + 1 + 1 + 1 = n + 3 by omega, ParametricHeatTail.diffusion_higher]
    simp only [norm_zero]
    positivity

/--
@isnad1 id=eq.2h4v.s6.460229d185fb from=translated src=- shape=87e9f84e vocab=f85a9e76
-/
theorem pressure_integrand_eq (d : TailData) {K X : ℝ} (hK : 0 < K) (hX : K < X) (η : ℝ) :
    squareChange (outgoingProfile d K η) d.h (diffusion η) K X / X =
      weightedJet (tailWeight d K true) true d.h K (-1) 0 (diffusion η) X := by
  simp only [weightedJet, tailWeight, editJet, ite_true]
  rw [squareCorrectionJet_zero]
  unfold squareChange edit
  rw [outgoingProfile_eq_powerTail d hK hX.le η, Real.rpow_neg_one]
  ring

/--
@isnad1 id=eq.2h4v.s5.63292ccf5539 from=translated src=- shape=9c36ba61 vocab=f87661d2
-/
theorem energy_integrand_eq (d : TailData) {K X : ℝ} (hK : 0 < K) (hX : K < X) (η : ℝ) :
    squareChange (outgoingProfile d K η) d.h (diffusion η) K X =
      weightedJet (tailWeight d K true) true d.h K 0 0 (diffusion η) X := by
  simp only [weightedJet, tailWeight, editJet, ite_true]
  rw [squareCorrectionJet_zero, Real.rpow_zero]
  unfold squareChange edit
  rw [outgoingProfile_eq_powerTail d hK hX.le η]
  ring

/--
@isnad1 id=eq.2h4v.s6.cfac1aed6798 from=translated src=- shape=f88a6d03 vocab=0fe115a2
-/
theorem angular_integrand_eq (d : TailData) {K X : ℝ} (hK : 0 < K) (hX : K < X) (η : ℝ) :
    Real.sqrt (2 * X) * change (outgoingProfile d K η) d.h (diffusion η) K X =
      Real.sqrt 2 * weightedJet (tailWeight d K false) false d.h K (1 / 2) 0 (diffusion η) X := by
  simp only [weightedJet, tailWeight, editJet, Bool.false_eq_true, ite_false, correctionJet_zero]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [Real.sqrt_eq_rpow]
  unfold change edit multiplier
  rw [outgoingProfile_eq_powerTail d hK hX.le η]
  ring

/--
@isnad1 id=eq.2h3v.s5.7be45e612c98 from=translated src=- shape=9ad78fb6 vocab=80d90dca
-/
theorem physicalDebt_eq_original (d : TailData) {K η : ℝ} (hK : 0 < K)
    (hη : η ∈ Icc (-1 : ℝ) 1) :
    physicalDebt d K η = ParametricTerminalCompensation.physicalDebt d K η := by
  simp only [physicalDebt, ParametricTerminalCompensation.physicalDebt,
    physicalPressure_eq_original d hK hη, physicalEnergy_eq_original d hK hη,
    physicalAngular_eq_original d hK hη]

/--
@isnad1 id=eq.2h3v.s5.e32fb5b2d940 from=translated src=- shape=c0654fe0 vocab=d9f309df
-/
theorem normalizedDebt_eq_original (d : TailData) {K η : ℝ} (hK : 0 < K)
    (hη : η ∈ Icc (-1 : ℝ) 1) :
    normalizedDebt d K η =
      TerminalCompensation.scaledDebt K (ParametricTerminalCompensation.physicalDebt d K η) := by
  rw [normalizedDebt, physicalDebt_eq_original d hK hη]

/--
@isnad1 id=iscompac.0h0v.s3.f62fea531f0f from=translated src=- shape=25b03439 vocab=9d769c2c
-/
theorem enlargedBand_isCompact : IsCompact enlargedBand := isCompact_Icc

/--
@isnad1 id=uniquedi.0h0v.s3.a19d27225505 from=translated src=- shape=e3d48bcb vocab=e4c778b4
-/
theorem enlargedBand_uniqueDiffOn : UniqueDiffOn ℝ enlargedBand :=
  uniqueDiffOn_Icc (by norm_num)

/--
@isnad1 id=le.0h0v.s6.de775873262e from=translated src=- shape=43dd42f0 vocab=f78047f5
-/
theorem physicalBand_subset_openNeighborhood :
    Icc (-1 : ℝ) 1 ⊆ Ioo (-(3 / 2 : ℝ)) (3 / 2) := by
  intro η hη
  constructor <;> linarith [hη.1, hη.2]

/--
@isnad1 id=eq.2h4v.s5.e6dbd56086a2 from=translated src=- shape=08555f33 vocab=93ec53e9
-/
theorem physicalEdit_eq_original (d : TailData) (K : ℝ) {η X : ℝ}
    (hη : η ∈ Icc (-1 : ℝ) 1) (hX : 0 < X) :
    physicalEdit d K η X = ParametricHeatTail.physicalEdit d K η X :=
  edit_eq_original (outgoingProfile d K η) d.h (ParametricHeatTail.diffusion_mem hη).1 hX

end NavierStokes.ExtendedHeatDebts
