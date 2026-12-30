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
/--
@isnad1 id=integrab.3h5v.s6.29b82e97dc99 from=translated src=- shape=3ed301ba vocab=76ade91c
-/
theorem chain_integrable (n : ℕ) {ν : ℝ} (hν : 0 ≤ ν) :
    Integrable (J n ν) μ := by
  obtain ⟨b, hi, hbound⟩ := hb n (ν + 1) (by linarith)
  exact hi.mono' (hm n ν hν)
    (hbound.mono fun t ht => ht ν ⟨hν, by linarith⟩)

/--
@isnad1 id=continuo.3h4v.s7.de459317c882 from=translated src=- shape=fb38ed7d vocab=4ee7c7ec
-/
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

/--
@isnad1 id=le.2h3v.s5.1dac3cae8f3b from=translated src=- shape=28ab8f92 vocab=5f392953
-/
theorem jetProduct_nonneg {a b : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (n : ℕ) :
    0 ≤ jetProduct a b n := by
  induction n generalizing a b with
  | zero => exact mul_nonneg (ha 0) (hb 0)
  | succ n ih =>
      exact add_nonneg (ih (fun i => ha (i + 1)) hb)
        (ih ha (fun i => hb (i + 1)))

/--
@isnad1 id=hasderiv.2h5v.s7.ac9f8b3860b0 from=translated src=- shape=3a1c794c vocab=ae14ecd0
-/
theorem jetProduct_hasDerivWithinAt {a b : ℕ → ℝ → ℝ} {s : Set ℝ} {ν : ℝ}
    (ha : ∀ i, HasDerivWithinAt (a i) (a (i + 1) ν) s ν)
    (hb : ∀ i, HasDerivWithinAt (b i) (b (i + 1) ν) s ν) (n : ℕ) :
    HasDerivWithinAt (fun u => jetProduct (fun i => a i u) (fun i => b i u) n)
      (jetProduct (fun i => a i ν) (fun i => b i ν) (n + 1)) s ν := by
  induction n generalizing a b with
  | zero => exact (ha 0).mul (hb 0)
  | succ n ih =>
      exact (ih (fun i => ha (i + 1)) hb).add (ih ha (fun i => hb (i + 1)))

/--
@isnad1 id=continuo.2h4v.s6.76a707a298e6 from=translated src=- shape=c996887b vocab=697d0662
-/
theorem jetProduct_continuousOn {a b : ℕ → ℝ → ℝ} {s : Set ℝ}
    (ha : ∀ i, ContinuousOn (a i) s) (hb : ∀ i, ContinuousOn (b i) s) (n : ℕ) :
    ContinuousOn (fun x => jetProduct (fun i => a i x) (fun i => b i x) n) s := by
  induction n generalizing a b with
  | zero => exact (ha 0).mul (hb 0)
  | succ n ih => exact (ih (fun i => ha (i + 1)) hb).add (ih ha (fun i => hb (i + 1)))

/--
@isnad1 id=le.5h6v.s7.53f623ad2992 from=translated src=- shape=604037ef vocab=8cc2e15d
-/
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

/--
@isnad1 id=eq.0h4v.s5.092d50ade488 from=translated src=- shape=f55ee812 vocab=0be67571
-/
theorem correctionJet_zero (h K ν X : ℝ) :
    correctionJet h K 0 ν X = multiplier h ν K X - 1 := by
  unfold correctionJet multiplier
  ring

/--
@isnad1 id=le.1h2v.s4.204ecb8ea0ec from=translated src=- shape=902071bf vocab=47f73ac4
-/
theorem heatJetBound_nonneg {h : ℝ} (hh : 0 < h) (n : ℕ) :
    0 ≤ heatJetBound h n := by
  exact mul_nonneg (abs_nonneg _)
    (Real.Gamma_pos_of_pos (by positivity : 0 < 1 + h + (n : ℝ))).le

/--
@isnad1 id=le.2h3v.s5.b8bead3efd62 from=translated src=- shape=7904d8a2 vocab=c017e2f3
-/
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

/--
@isnad1 id=eq.0h4v.s5.31de4890cad1 from=translated src=- shape=69c39111 vocab=847cdcc8
-/
theorem squareCorrectionJet_zero (h K ν X : ℝ) :
    squareCorrectionJet h K 0 ν X = multiplier h ν K X ^ 2 - 1 := by
  simp only [squareCorrectionJet, jetProduct, correctionJet_zero]
  ring

/--
@isnad1 id=le.2h3v.s5.11af699e4dfe from=translated src=- shape=7904d8a2 vocab=60de37fc
-/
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

/--
@isnad1 id=le.2h4v.s5.177f5d7bbc83 from=translated src=- shape=c74f084f vocab=84c33c9f
-/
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

/--
@isnad1 id=le.0h2v.s4.0bcd4970f519 from=translated src=- shape=0d4521f5 vocab=df9323ba
-/
theorem tailSize_nonneg (d : TailData) (square : Bool) : 0 ≤ tailSize d square := by
  cases square
  · exact (outgoingAmplitude_pos d).le
  · exact sq_nonneg _

/--
@isnad1 id=continuo.1h3v.s5.022651c75046 from=translated src=- shape=cb489260 vocab=562f7bec
-/
theorem tailWeight_continuousOn (d : TailData) {K : ℝ} (hK : 0 < K) (square : Bool) :
    ContinuousOn (tailWeight d K square) (Ioi K) := by
  have hc := (powerTail_contDiffOn hK d.h (outgoingAmplitude d) (outgoingShape_contDiff d)).continuousOn
  cases square
  · exact hc.mono (Ioi_subset_Ioi hK.le)
  · exact (hc.pow 2).mono (Ioi_subset_Ioi hK.le)

/--
@isnad1 id=le.2h4v.s6.458a29b743fc from=translated src=- shape=8cc4c82d vocab=7e8deecf
-/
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

/--
@isnad1 id=le.1h4v.s5.012d2b2d211d from=translated src=- shape=c0bb0f88 vocab=201cd187
-/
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

/--
@isnad1 id=eq.1h3v.s5.bfc15e89400a from=translated src=- shape=abfe68b3 vocab=c6c589c1
-/
theorem physicalPressure_eq (d : TailData) {K : ℝ} (hK : 0 < K) (eta : ℝ) :
    physicalPressure d K eta = nuDebtJet d K true (-1) 0 (diffusion eta) := by
  rw [physicalPressure, outgoing_pressureDebt_eq d (diffusion eta) eta hK, pressureDebt_eq]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro X hX
  simp only [weightedJet, tailWeight, editJet, ite_true]
  rw [squareCorrectionJet_zero]
  dsimp only [squareChange, edit]
  ring

/--
@isnad1 id=eq.1h3v.s5.094b575fabbb from=translated src=- shape=1e0f7914 vocab=da5ff1fc
-/
theorem physicalEnergy_eq (d : TailData) {K : ℝ} (hK : 0 < K) (eta : ℝ) :
    physicalEnergy d K eta = nuDebtJet d K true 0 0 (diffusion eta) := by
  rw [physicalEnergy, outgoing_energyDebt_eq d (diffusion eta) eta hK]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro X hX
  simp only [weightedJet, tailWeight, editJet, ite_true]
  rw [squareCorrectionJet_zero, Real.rpow_zero]
  dsimp only [squareChange, edit]
  ring

/--
@isnad1 id=eq.1h3v.s6.1a45ba775c1c from=translated src=- shape=027373ca vocab=5c443641
-/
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

/--
@isnad1 id=contdiff.0h0v.s5.9b917b45cac9 from=translated src=- shape=3cea26be vocab=0bccb3c5
-/
theorem diffusion_contDiff : ContDiff ℝ ∞ diffusion :=
  contDiff_const.sub (contDiff_id.pow 2)

/--
@isnad1 id=mem.1h1v.s5.f60bb75c0032 from=translated src=- shape=ef75474a vocab=fe10aed1
-/
theorem diffusion_mem {eta : ℝ} (hη : eta ∈ Icc (-1 : ℝ) 1) :
    diffusion eta ∈ Icc (0 : ℝ) 1 := by
  have hp := mul_nonneg (show 0 ≤ 1 - eta by linarith [hη.2])
    (show 0 ≤ 1 + eta by linarith [hη.1])
  dsimp [diffusion]
  constructor <;> nlinarith [sq_nonneg eta]

/--
@isnad1 id=hasderiv.0h1v.s5.a77e96bb25d5 from=translated src=- shape=197c9558 vocab=16c11e83
-/
theorem diffusion_hasDerivAt (eta : ℝ) : HasDerivAt diffusion (-2 * eta) eta := by
  convert! (hasDerivAt_const eta (1 : ℝ)).sub ((hasDerivAt_id eta).pow 2) using 1 ;
    simp only [Nat.cast_ofNat, id_eq] ; ring

/--
@isnad1 id=eq.0h0v.s5.f469a9ebbafe from=translated src=- shape=8a270c82 vocab=1bd1cdc2
-/
theorem diffusion_deriv : deriv diffusion = fun eta => -2 * eta :=
  funext fun eta => (diffusion_hasDerivAt eta).deriv

/--
@isnad1 id=eq.0h0v.s5.b20f84d7877f from=translated src=- shape=89f9afc1 vocab=2a241651
-/
theorem diffusion_second : iteratedDeriv 2 diffusion = fun _ => -2 := by
  rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, diffusion_deriv]
  funext eta
  simp

/--
@isnad1 id=eq.0h1v.s5.1cc1a2840191 from=translated src=- shape=d0b49680 vocab=c6eceff8
-/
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

/--
@isnad1 id=le.2h2v.s8.d4b55e300fbb from=translated src=- shape=30119332 vocab=f1dbe985
-/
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

/--
@isnad1 id=le.1h4v.s5.a2334a74e89c from=translated src=- shape=c0bb0f88 vocab=4a08f5b3
-/
theorem etaConstant_nonneg (d : TailData) (square : Bool) {q : ℝ}
    (hq : tailDecay d square + q < 0) (n : ℕ) : 0 ≤ etaConstant d square q n := by
  unfold etaConstant
  exact mul_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => nuConstant_nonneg d square hq i)) (by positivity)

/--
@isnad1 id=lt.0h1v.s4.a6219a817e8a from=translated src=- shape=54c7aaac vocab=08d8aa0e
-/
theorem pressure_decay (d : TailData) : tailDecay d true + (-1) < 0 := by
  dsimp [tailDecay, exponent]
  linarith [d.h_pos]

/--
@isnad1 id=lt.0h1v.s4.a9b08243fb13 from=translated src=- shape=db74e098 vocab=1a1fa6e6
-/
theorem energy_decay (d : TailData) : tailDecay d true + 0 < 0 := by
  dsimp [tailDecay, exponent]
  linarith [d.h_pos]

/--
@isnad1 id=lt.0h1v.s5.f753d545fb1f from=translated src=- shape=81d86256 vocab=d90df139
-/
theorem angular_decay (d : TailData) : tailDecay d false + (1 / 2) < 0 := by
  dsimp [tailDecay, exponent]
  linarith [d.h_pos]

/-! ## Endpoint jets and the velocity in physical units -/

/--
@isnad1 id=eq.1h3v.s5.1ec273b44c54 from=translated src=- shape=8f0b58ba vocab=da3267d0
-/
theorem multiplier_zero {h : ℝ} (hh : 0 < h) (K X : ℝ) : multiplier h 0 K X = 1 := by
  simp [multiplier, RadialHeatProfile.profile_zero (a := 1 + h) (by linarith)]

/--
@isnad1 id=and.1h3v.s5.b38e7bddc468 from=translated src=- shape=7c303828 vocab=3d1b9421
-/
theorem physical_debts_zero (d : TailData) (K : ℝ) {eta : ℝ} (hη : diffusion eta = 0) :
    physicalPressure d K eta = 0 ∧ physicalEnergy d K eta = 0 ∧ physicalAngular d K eta = 0 := by
  simp [physicalPressure, physicalEnergy, physicalAngular, pressureDebt, energyDebt, angularDebt,
    hη, squareChange, change, edit, multiplier_zero d.h_pos]

noncomputable def physicalEdit (d : TailData) (K eta X : ℝ) : ℝ :=
  outgoingEdit d (diffusion eta) K eta X

/--
@isnad1 id=lt.2h4v.s5.96bcfd836f05 from=translated src=- shape=39c62da2 vocab=1f5ba08f
-/
theorem physicalEdit_pos (d : TailData) (K : ℝ) {eta X : ℝ}
    (hη : eta ∈ Icc (-1 : ℝ) 1) (hX : 0 < X) : 0 < physicalEdit d K eta X :=
  outgoingEdit_pos d (diffusion_mem hη).1 hX eta

/--
@isnad1 id=eq.3h4v.s5.111f4335da76 from=translated src=- shape=15bd9034 vocab=bfa5e4c0
-/
theorem physicalEdit_before (d : TailData) {K X : ℝ} (hK : 0 < K) (hX : 0 < X)
    (hXK : X ≤ K) (eta : ℝ) : physicalEdit d K eta X = outgoingProfile d K eta X :=
  outgoingEdit_before d (diffusion eta) eta hK hX hXK

/--
@isnad1 id=eq.2h3v.s6.5937268a8789 from=translated src=- shape=dc024f39 vocab=2d45d4a4
-/
theorem diffusion_of_physical_coordinates {q τ z : ℝ} (hq : 0 < q) (hrel : q = τ + z ^ 2) :
    diffusion (z / Real.sqrt q) = τ / q := by
  unfold diffusion
  rw [div_pow, Real.sq_sqrt hq.le]
  field_simp [hq.ne']
  linarith

/--
@isnad1 id=eq.2h3v.s6.a1337a844893 from=translated src=- shape=ca9c3d13 vocab=580309d8
-/
theorem heat_ratio_physical {q s τ : ℝ} (hq : 0 < q) (hs : 0 < s) :
    2 * (τ / q) / (s / q) = 2 * τ / s := by
  field_simp [hq.ne', hs.ne']

/-- The similarity prefactor cancels all powers of `q`. The carrier is
exactly a constant times `s^(-A) H(2 tau / s)`.
@isnad1 id=eq.5h6v.s8.ff234f30c6e1 from=translated src=- shape=74ab968a vocab=e600db55
-/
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

/--
@isnad1 id=eq.5h6v.s7.5800c7189848 from=translated src=- shape=7d5891e6 vocab=dae07918
-/
theorem physicalEdit_eventual_heat_carrier (d : TailData) {K q s τ eta : ℝ}
    (hK : 0 < K) (hq : 0 < q) (hs : 0 < s) (hν : diffusion eta = τ / q)
    (hlate : 3 ≤ Real.log ((s / q) / K) + 1 / 5) :
    q ^ (-exponent d.h) * physicalEdit d K eta (s / q) =
      (outgoingAmplitude d * K ^ exponent d.h) *
        RadialHeatProfile.spatialProfile (1 + d.h) τ s := by
  rw [physicalEdit_heat_carrier d hK hq hs hν (by linarith), tailShape_late d hlate, mul_one]

/-! The eta derivatives are not identically zero. In particular, the actual
one-sided angular derivative at the physical endpoint `eta = 1` is positive. -/

/--
@isnad1 id=lt.2h2v.s5.2cc64adfb1d4 from=translated src=- shape=ef926fc7 vocab=18f41453
-/
theorem switch_pos {K X : ℝ} (hK : 0 < K) (hX : K < X) : 0 < switch K X := by
  have hl : 0 < Real.log (X / K) := Real.log_pos ((one_lt_div hK).mpr hX)
  exact div_pos (FlatCutoff.edge_pos 1 (div_pos hl (by norm_num)))
    (OutgoingSchedule.sigma_denom_pos _)

/--
@isnad1 id=lt.2h2v.s5.698b967480ba from=translated src=- shape=848e3298 vocab=ee56ef76
-/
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
