import Tengoku.NavierStokesEuler.NavierStokes.HeatTailEdit
import Tengoku.Seed.Analysis.Calculus.ContDiff.Bounds
import Tengoku.Seed.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# The physical heat edit: diffusion is `1 - eta^2`

The diffusion variable is allowed to reach zero.  All endpoint derivatives
below are derivatives within the closed parameter domain; no extension to
negative diffusion is assumed.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NavierStokes.ParametricHeatTail

/-! ## Differentiation of dominated derivative chains on the closed half-line -/

section IntegralChain

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {J : ℕ → ℝ → α → ℝ}

/-- The domination is uniform in the parameter on each bounded interval.-/
def ChainDominated (J : ℕ → ℝ → α → ℝ) (μ : Measure α) : Prop :=
  ∀ n L, 0 < L → ∃ b : α → ℝ, Integrable b μ ∧
    ∀ᵐ t ∂μ, ∀ ν ∈ Icc (0 : ℝ) L, ‖J n ν t‖ ≤ b t

variable
  (hJ : ∀ᵐ t ∂μ, ∀ n ν, 0 ≤ ν →
    HasDerivWithinAt (fun u => J n u t) (J (n + 1) ν t) (Ici 0) ν)
  (hm : ∀ n ν, 0 ≤ ν → AEStronglyMeasurable (J n ν) μ)
  (hb : ChainDominated J μ)

include hJ hm hb

omit hJ in
theorem chain_integrable (n : ℕ) {ν : ℝ} (hν : 0 ≤ ν) :
    Integrable (J n ν) μ := by
  obtain ⟨b, hi, hbound⟩ := hb n (ν + 1) (by linarith)
  exact hi.mono' (hm n ν hν)
    (hbound.mono fun t ht => ht ν ⟨hν, by linarith⟩)

theorem integral_chain_continuousOn (n : ℕ) :
    ContinuousOn (fun ν => ∫ t, J n ν t ∂μ) (Ici 0) := by
  intro ν hν
  obtain ⟨b, hi, hbound⟩ := hb n (ν + 1) (by linarith [show 0 ≤ ν from hν])
  have hev : ∀ᶠ u in 𝓝[Ici 0] ν, u ∈ Icc (0 : ℝ) (ν + 1) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show ν < ν + 1 by linarith)).filter_mono nhdsWithin_le_nhds]
      with u hu hu'
    exact ⟨hu, hu'.le⟩
  apply tendsto_integral_filter_of_dominated_convergence b
  · exact hev.mono fun u hu => hm n u hu.1
  · exact hev.mono fun u hu => hbound.mono fun t ht => ht u hu
  · exact hi
  · filter_upwards [hJ] with t ht
    exact (ht n ν hν).continuousWithinAt

end IntegralChain

/-! ## Explicit algebra of genuine derivative chains -/

/-- Recursive Leibniz product. Its derivative identity is proved below.-/
noncomputable def jetProduct (a b : ℕ → ℝ) : ℕ → ℝ
  | 0 => a 0 * b 0
  | n + 1 => jetProduct (fun i => a (i + 1)) b n +
      jetProduct a (fun i => b (i + 1)) n

theorem jetProduct_nonneg {a b : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (n : ℕ) :
    0 ≤ jetProduct a b n := by
  induction n generalizing a b with
  | zero => exact mul_nonneg (ha 0) (hb 0)
  | succ n ih =>
      exact add_nonneg (ih (fun i => ha (i + 1)) hb)
        (ih ha (fun i => hb (i + 1)))

theorem jetProduct_hasDerivWithinAt {a b : ℕ → ℝ → ℝ} {s : Set ℝ} {ν : ℝ}
    (ha : ∀ i, HasDerivWithinAt (a i) (a (i + 1) ν) s ν)
    (hb : ∀ i, HasDerivWithinAt (b i) (b (i + 1) ν) s ν) (n : ℕ) :
    HasDerivWithinAt (fun u => jetProduct (fun i => a i u) (fun i => b i u) n)
      (jetProduct (fun i => a i ν) (fun i => b i ν) (n + 1)) s ν := by
  induction n generalizing a b with
  | zero => exact (ha 0).mul (hb 0)
  | succ n ih =>
      exact (ih (fun i => ha (i + 1)) hb).add (ih ha (fun i => hb (i + 1)))

theorem jetProduct_continuousOn {a b : ℕ → ℝ → ℝ} {s : Set ℝ}
    (ha : ∀ i, ContinuousOn (a i) s) (hb : ∀ i, ContinuousOn (b i) s) (n : ℕ) :
    ContinuousOn (fun x => jetProduct (fun i => a i x) (fun i => b i x) n) s := by
  induction n generalizing a b with
  | zero => exact (ha 0).mul (hb 0)
  | succ n ih => exact (ih (fun i => ha (i + 1)) hb).add (ih ha (fun i => hb (i + 1)))

theorem jetProduct_bound {a b A B : ℕ → ℝ} {X : ℝ} (hX : 1 ≤ X)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (ha : ∀ i, |a i| ≤ A i / X) (hb : ∀ i, |b i| ≤ B i / X) (n : ℕ) :
    |jetProduct a b n| ≤ jetProduct A B n / X := by
  have hXp : 0 < X := lt_of_lt_of_le zero_lt_one hX
  induction n generalizing a b A B with
  | zero =>
      change |a 0 * b 0| ≤ A 0 * B 0 / X
      rw [abs_mul]
      calc
        _ ≤ (A 0 / X) * (B 0 / X) :=
          mul_le_mul (ha 0) (hb 0) (abs_nonneg _) (div_nonneg (hA 0) hXp.le)
        _ ≤ A 0 * B 0 / X := by
          rw [div_mul_div_comm]
          exact div_le_div_of_nonneg_left (mul_nonneg (hA 0) (hB 0)) hXp
            (by nlinarith)
  | succ n ih =>
      calc
        _ ≤ |jetProduct (fun i => a (i + 1)) b n| +
            |jetProduct a (fun i => b (i + 1)) n| := abs_add_le _ _
        _ ≤ jetProduct (fun i => A (i + 1)) B n / X +
            jetProduct A (fun i => B (i + 1)) n / X :=
          add_le_add (ih (fun i => hA (i + 1)) hB (fun i => ha (i + 1)) hb)
            (ih hA (fun i => hB (i + 1)) ha (fun i => hb (i + 1)))
        _ = _ := by rw [← add_div]; rfl

/-! ## The actual diffusion jets of the switched multiplier -/

open HeatTailEdit

noncomputable def heatJetBound (h : ℝ) (n : ℕ) : ℝ :=
  |(Real.Gamma (1 + h))⁻¹ * RadialHeatProfile.derivativeCoeff (1 + h) n| *
    Real.Gamma (1 + h + (n : ℝ))

noncomputable def correctionJet (h K : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, ν, X => switch K X * (RadialHeatProfile.profile (1 + h) (2 * ν / X) - 1)
  | n + 1, ν, X => switch K X * (2 / X) ^ (n + 1) *
      RadialHeatProfile.profileJet (1 + h) (n + 1) (2 * ν / X)

noncomputable def correctionBound (h L : ℝ) : ℕ → ℝ
  | 0 => heatConstant h L
  | n + 1 => 2 ^ (n + 1) * heatJetBound h (n + 1)

theorem correctionJet_zero (h K ν X : ℝ) :
    correctionJet h K 0 ν X = multiplier h ν K X - 1 := by
  unfold correctionJet multiplier
  ring

theorem heatJetBound_nonneg {h : ℝ} (hh : 0 < h) (n : ℕ) :
    0 ≤ heatJetBound h n := by
  exact mul_nonneg (abs_nonneg _)
    (Real.Gamma_pos_of_pos (by positivity : 0 < 1 + h + (n : ℝ))).le

theorem correctionBound_nonneg {h L : ℝ} (hh : 0 < h) (hL : 0 ≤ L) (n : ℕ) :
    0 ≤ correctionBound h L n := by
  cases n with
  | zero => dsimp [correctionBound, heatConstant]; positivity
  | succ n => exact mul_nonneg (by positivity) (heatJetBound_nonneg hh _)

/-- All diffusion derivatives of `M^2-1`, with `M` the actual switched multiplier.-/
noncomputable def squareCorrectionJet (h K : ℝ) (n : ℕ) (ν X : ℝ) : ℝ :=
  2 * correctionJet h K n ν X +
    jetProduct (fun i => correctionJet h K i ν X) (fun i => correctionJet h K i ν X) n

noncomputable def squareCorrectionBound (h L : ℝ) (n : ℕ) : ℝ :=
  2 * correctionBound h L n + jetProduct (correctionBound h L) (correctionBound h L) n

theorem squareCorrectionJet_zero (h K ν X : ℝ) :
    squareCorrectionJet h K 0 ν X = multiplier h ν K X ^ 2 - 1 := by
  simp only [squareCorrectionJet, jetProduct, correctionJet_zero]
  ring

theorem squareCorrectionBound_nonneg {h L : ℝ} (hh : 0 < h) (hL : 0 ≤ L) (n : ℕ) :
    0 ≤ squareCorrectionBound h L n := by
  exact add_nonneg (mul_nonneg (by norm_num) (correctionBound_nonneg hh hL n))
    (jetProduct_nonneg (correctionBound_nonneg hh hL) (correctionBound_nonneg hh hL) n)

/-! ## Actual improper integrals of the diffusion jets -/

/-- `false` selects the linear edit, `true` the square edit.-/
noncomputable def editJet (square : Bool) (h K : ℝ) (n : ℕ) (ν X : ℝ) : ℝ :=
  if square then squareCorrectionJet h K n ν X else correctionJet h K n ν X

noncomputable def editBound (square : Bool) (h L : ℝ) (n : ℕ) : ℝ :=
  if square then squareCorrectionBound h L n else correctionBound h L n

theorem editBound_nonneg {h L : ℝ} (hh : 0 < h) (hL : 0 ≤ L) (square : Bool) (n : ℕ) :
    0 ≤ editBound square h L n := by
  cases square
  · exact correctionBound_nonneg hh hL n
  · exact squareCorrectionBound_nonneg hh hL n

noncomputable def weightedJet (W : ℝ → ℝ) (square : Bool) (h K q : ℝ)
    (n : ℕ) (ν X : ℝ) : ℝ := X ^ q * W X * editJet square h K n ν X

noncomputable def weightedDebtJet (W : ℝ → ℝ) (square : Bool) (h K q : ℝ)
    (n : ℕ) (ν : ℝ) : ℝ := ∫ X in Ioi K, weightedJet W square h K q n ν X

section Weighted

variable {W : ℝ → ℝ} {h K p q B : ℝ}
  (hh : 0 < h) (hK : 1 ≤ K)
  (hW : ContinuousOn W (Ioi K))
  (hB : 0 ≤ B)
  (hweight : ∀ X ∈ Ioi K, |W X| ≤ B * (X / K) ^ p)
  (hpq : p + q < 0)

include hh hK

include hW

include hB hweight

include hpq

end Weighted

/-! ## The actual outgoing shape and the three physical debts -/

open OutgoingTail

noncomputable def tailWeight (d : TailData) (K : ℝ) (square : Bool) (X : ℝ) : ℝ :=
  if square then (powerTail d.h (outgoingAmplitude d) K (outgoingShape d) X) ^ 2
  else powerTail d.h (outgoingAmplitude d) K (outgoingShape d) X

noncomputable def tailDecay (d : TailData) (square : Bool) : ℝ :=
  if square then -2 * exponent d.h else -exponent d.h

noncomputable def tailSize (d : TailData) (square : Bool) : ℝ :=
  if square then outgoingAmplitude d ^ 2 else outgoingAmplitude d

noncomputable def nuDebtJet (d : TailData) (K : ℝ) (square : Bool) (q : ℝ)
    (n : ℕ) (ν : ℝ) : ℝ := weightedDebtJet (tailWeight d K square) square d.h K q n ν

noncomputable def nuConstant (d : TailData) (square : Bool) (q : ℝ) (n : ℕ) : ℝ :=
  tailSize d square * editBound square d.h 1 n / (-tailDecay d square - q)

theorem tailSize_nonneg (d : TailData) (square : Bool) : 0 ≤ tailSize d square := by
  cases square
  · exact (outgoingAmplitude_pos d).le
  · exact sq_nonneg _

theorem tailWeight_continuousOn (d : TailData) {K : ℝ} (hK : 0 < K) (square : Bool) :
    ContinuousOn (tailWeight d K square) (Ioi K) := by
  have hc := (powerTail_contDiffOn hK d.h (outgoingAmplitude d) (outgoingShape_contDiff d)).continuousOn
  cases square
  · exact hc.mono (Ioi_subset_Ioi hK.le)
  · exact (hc.pow 2).mono (Ioi_subset_Ioi hK.le)

theorem tailWeight_bound (d : TailData) {K : ℝ} (hK : 0 < K) (square : Bool)
    (X : ℝ) (hX : X ∈ Ioi K) :
    |tailWeight d K square X| ≤ tailSize d square * (X / K) ^ tailDecay d square := by
  cases square
  · simpa only [tailWeight, Bool.false_eq_true, ite_false, tailSize, tailDecay, mul_one] using
      powerTail_bound hK (outgoingAmplitude_pos d).le hX.le d.h
        (M := 1) (fun t _ => outgoingShape_bound d t)
  · simp only [tailWeight, ite_true, tailSize, tailDecay]
    rw [abs_of_nonneg (sq_nonneg (powerTail d.h (outgoingAmplitude d) K (outgoingShape d) X))]
    simpa only [one_pow, mul_one] using
      powerTail_square_bound hK (outgoingAmplitude_pos d).le (show (0 : ℝ) ≤ 1 by norm_num)
        hX.le d.h (fun t _ => outgoingShape_bound d t)

theorem nuConstant_nonneg (d : TailData) (square : Bool) {q : ℝ}
    (hq : tailDecay d square + q < 0) (n : ℕ) : 0 ≤ nuConstant d square q n := by
  exact div_nonneg (mul_nonneg (tailSize_nonneg d square)
    (editBound_nonneg d.h_pos (by norm_num) square n)) (by linarith)

noncomputable def diffusion (eta : ℝ) : ℝ := 1 - eta ^ 2

noncomputable def physicalPressure (d : TailData) (K eta : ℝ) : ℝ :=
  pressureDebt (outgoingProfile d K eta) d.h (diffusion eta) K

noncomputable def physicalEnergy (d : TailData) (K eta : ℝ) : ℝ :=
  energyDebt (outgoingProfile d K eta) d.h (diffusion eta) K

noncomputable def physicalAngular (d : TailData) (K eta : ℝ) : ℝ :=
  angularDebt (outgoingProfile d K eta) d.h (diffusion eta) K

theorem physicalPressure_eq (d : TailData) {K : ℝ} (hK : 0 < K) (eta : ℝ) :
    physicalPressure d K eta = nuDebtJet d K true (-1) 0 (diffusion eta) := by
  rw [physicalPressure, outgoing_pressureDebt_eq d (diffusion eta) eta hK, pressureDebt_eq]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro X hX
  simp only [weightedJet, tailWeight, editJet, ite_true]
  rw [squareCorrectionJet_zero]
  dsimp only [squareChange, edit]
  ring

theorem physicalEnergy_eq (d : TailData) {K : ℝ} (hK : 0 < K) (eta : ℝ) :
    physicalEnergy d K eta = nuDebtJet d K true 0 0 (diffusion eta) := by
  rw [physicalEnergy, outgoing_energyDebt_eq d (diffusion eta) eta hK]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro X hX
  simp only [weightedJet, tailWeight, editJet, ite_true]
  rw [squareCorrectionJet_zero, Real.rpow_zero]
  dsimp only [squareChange, edit]
  ring

theorem physicalAngular_eq (d : TailData) {K : ℝ} (hK : 0 < K) (eta : ℝ) :
    physicalAngular d K eta = Real.sqrt 2 * nuDebtJet d K false (1 / 2) 0 (diffusion eta) := by
  rw [physicalAngular, outgoing_angularDebt_eq d (diffusion eta) eta hK, angularDebt_eq]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro X hX
  simp only [weightedJet, tailWeight, editJet, Bool.false_eq_true, ite_false]
  rw [correctionJet_zero]
  dsimp only [change, edit]
  ring

/-! ## Composition with the physical diffusion `1 - eta^2` -/

theorem diffusion_contDiff : ContDiff ℝ ∞ diffusion :=
  contDiff_const.sub (contDiff_id.pow 2)

theorem diffusion_mem {eta : ℝ} (hη : eta ∈ Icc (-1 : ℝ) 1) :
    diffusion eta ∈ Icc (0 : ℝ) 1 := by
  have hp := mul_nonneg (show 0 ≤ 1 - eta by linarith [hη.2])
    (show 0 ≤ 1 + eta by linarith [hη.1])
  dsimp [diffusion]
  constructor <;> nlinarith [sq_nonneg eta]

theorem diffusion_hasDerivAt (eta : ℝ) : HasDerivAt diffusion (-2 * eta) eta := by
  convert! (hasDerivAt_const eta (1 : ℝ)).sub ((hasDerivAt_id eta).pow 2) using 1 ;
    simp only [Nat.cast_ofNat, id_eq] ; ring

theorem diffusion_deriv : deriv diffusion = fun eta => -2 * eta :=
  funext fun eta => (diffusion_hasDerivAt eta).deriv

theorem diffusion_second : iteratedDeriv 2 diffusion = fun _ => -2 := by
  rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, diffusion_deriv]
  funext eta
  simp

theorem diffusion_higher (n : ℕ) : iteratedDeriv (n + 3) diffusion = fun _ => 0 := by
  induction n with
  | zero =>
      rw [show 0 + 3 = 2 + 1 from rfl, iteratedDeriv_succ, diffusion_second]
      funext eta
      exact deriv_const eta (-2 : ℝ)
  | succ n ih =>
      rw [show n + 1 + 3 = (n + 3) + 1 by omega, iteratedDeriv_succ, ih]
      funext eta
      exact deriv_const eta (0 : ℝ)

theorem diffusion_jet_bound {eta : ℝ} (hη : eta ∈ Icc (-1 : ℝ) 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedFDerivWithin ℝ n diffusion (Icc (-1 : ℝ) 1) eta‖ ≤ (2 : ℝ) ^ n := by
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc (by norm_num))
    ((diffusion_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) hη,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  rcases n with _ | n
  · omega
  rcases n with _ | n
  · rw [iteratedDeriv_one, diffusion_deriv, Real.norm_eq_abs, abs_mul]
    norm_num
    exact abs_le.mpr hη
  rcases n with _ | n
  · rw [diffusion_second]
    norm_num
  · rw [show n + 1 + 1 + 1 = n + 3 by omega, diffusion_higher]
    simp only [norm_zero]
    positivity

noncomputable def etaDebt (d : TailData) (K : ℝ) (square : Bool) (q eta : ℝ) : ℝ :=
  nuDebtJet d K square q 0 (diffusion eta)

noncomputable def etaConstant (d : TailData) (square : Bool) (q : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * (∑ i ∈ Finset.range (n + 1), nuConstant d square q i) * 2 ^ n

theorem etaConstant_nonneg (d : TailData) (square : Bool) {q : ℝ}
    (hq : tailDecay d square + q < 0) (n : ℕ) : 0 ≤ etaConstant d square q n := by
  unfold etaConstant
  exact mul_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => nuConstant_nonneg d square hq i)) (by positivity)

theorem pressure_decay (d : TailData) : tailDecay d true + (-1) < 0 := by
  dsimp [tailDecay, exponent]
  linarith [d.h_pos]

theorem energy_decay (d : TailData) : tailDecay d true + 0 < 0 := by
  dsimp [tailDecay, exponent]
  linarith [d.h_pos]

theorem angular_decay (d : TailData) : tailDecay d false + (1 / 2) < 0 := by
  dsimp [tailDecay, exponent]
  linarith [d.h_pos]

/-! ## Endpoint jets and the velocity in physical units -/

theorem multiplier_zero {h : ℝ} (hh : 0 < h) (K X : ℝ) : multiplier h 0 K X = 1 := by
  simp [multiplier, RadialHeatProfile.profile_zero (a := 1 + h) (by linarith)]

theorem physical_debts_zero (d : TailData) (K : ℝ) {eta : ℝ} (hη : diffusion eta = 0) :
    physicalPressure d K eta = 0 ∧ physicalEnergy d K eta = 0 ∧ physicalAngular d K eta = 0 := by
  simp [physicalPressure, physicalEnergy, physicalAngular, pressureDebt, energyDebt, angularDebt,
    hη, squareChange, change, edit, multiplier_zero d.h_pos]

noncomputable def physicalEdit (d : TailData) (K eta X : ℝ) : ℝ :=
  outgoingEdit d (diffusion eta) K eta X

theorem physicalEdit_pos (d : TailData) (K : ℝ) {eta X : ℝ}
    (hη : eta ∈ Icc (-1 : ℝ) 1) (hX : 0 < X) : 0 < physicalEdit d K eta X :=
  outgoingEdit_pos d (diffusion_mem hη).1 hX eta

theorem physicalEdit_before (d : TailData) {K X : ℝ} (hK : 0 < K) (hX : 0 < X)
    (hXK : X ≤ K) (eta : ℝ) : physicalEdit d K eta X = outgoingProfile d K eta X :=
  outgoingEdit_before d (diffusion eta) eta hK hX hXK

theorem diffusion_of_physical_coordinates {q τ z : ℝ} (hq : 0 < q) (hrel : q = τ + z ^ 2) :
    diffusion (z / Real.sqrt q) = τ / q := by
  unfold diffusion
  rw [div_pow, Real.sq_sqrt hq.le]
  field_simp [hq.ne']
  linarith

theorem heat_ratio_physical {q s τ : ℝ} (hq : 0 < q) (hs : 0 < s) :
    2 * (τ / q) / (s / q) = 2 * τ / s := by
  field_simp [hq.ne', hs.ne']

/-- The similarity prefactor cancels all powers of `q`. The carrier is
exactly a constant times `s^(-A) H(2 tau / s)`.-/
theorem physicalEdit_heat_carrier (d : TailData) {K q s τ eta : ℝ}
    (hK : 0 < K) (hq : 0 < q) (hs : 0 < s) (hν : diffusion eta = τ / q)
    (hfull : 1 / 2 ≤ Real.log ((s / q) / K) + 1 / 5) :
    q ^ (-exponent d.h) * physicalEdit d K eta (s / q) =
      (outgoingAmplitude d * K ^ exponent d.h) *
        RadialHeatProfile.spatialProfile (1 + d.h) τ s *
          tailShape d (Real.log ((s / q) / K) + 1 / 5) := by
  unfold physicalEdit
  rw [outgoingEdit_heat_factorization d (diffusion eta) eta hK (div_pos hs hq) hfull, hν]
  have hexp : RadialHeatProfile.spatialExponent (1 + d.h) = -exponent d.h := by
    unfold RadialHeatProfile.spatialExponent exponent
    ring
  have hp : (s / q) ^ (-exponent d.h) = s ^ (-exponent d.h) * q ^ exponent d.h := by
    rw [Real.div_rpow hs.le hq.le, Real.rpow_neg hq.le, div_inv_eq_mul]
  have hcancel : q ^ (-exponent d.h) * q ^ exponent d.h = 1 := by
    rw [Real.rpow_neg hq.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hq _).ne']
  simp only [RadialHeatProfile.spatialProfile, hexp, heat_ratio_physical hq hs, hp]
  calc
    _ = (q ^ (-exponent d.h) * q ^ exponent d.h) *
        ((outgoingAmplitude d * K ^ exponent d.h) *
          (s ^ (-exponent d.h) * RadialHeatProfile.profile (1 + d.h) (2 * τ / s)) *
            tailShape d (Real.log ((s / q) / K) + 1 / 5)) := by ring
    _ = _ := by rw [hcancel, one_mul]

theorem physicalEdit_eventual_heat_carrier (d : TailData) {K q s τ eta : ℝ}
    (hK : 0 < K) (hq : 0 < q) (hs : 0 < s) (hν : diffusion eta = τ / q)
    (hlate : 3 ≤ Real.log ((s / q) / K) + 1 / 5) :
    q ^ (-exponent d.h) * physicalEdit d K eta (s / q) =
      (outgoingAmplitude d * K ^ exponent d.h) *
        RadialHeatProfile.spatialProfile (1 + d.h) τ s := by
  rw [physicalEdit_heat_carrier d hK hq hs hν (by linarith), tailShape_late d hlate, mul_one]

/-! The eta derivatives are not identically zero. In particular, the actual
one-sided angular derivative at the physical endpoint `eta = 1` is positive. -/

theorem switch_pos {K X : ℝ} (hK : 0 < K) (hX : K < X) : 0 < switch K X := by
  have hl : 0 < Real.log (X / K) := Real.log_pos ((one_lt_div hK).mpr hX)
  exact div_pos (FlatCutoff.edge_pos 1 (div_pos hl (by norm_num)))
    (OutgoingSchedule.sigma_denom_pos _)

theorem profile_first_jet_neg {h z : ℝ} (hh : 0 < h) (hz : 0 ≤ z) :
    RadialHeatProfile.profileJet (1 + h) 1 z < 0 := by
  have hg : 0 < (Real.Gamma (1 + h))⁻¹ :=
    inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))
  have hm := RadialHeatProfile.moment_pos (a := 1 + h) (by linarith) 1 hz
  have he : RadialHeatProfile.profileJet (1 + h) 1 z =
      ((Real.Gamma (1 + h))⁻¹ * (-h)) * RadialHeatProfile.moment (1 + h) 1 z := by
    simp only [RadialHeatProfile.profileJet, RadialHeatProfile.derivativeCoeff,
      Nat.cast_zero, sub_zero]
    ring
  rw [he]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hg (neg_neg_of_pos hh)) hm

end NavierStokes.ParametricHeatTail
