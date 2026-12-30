import Tengoku.NavierStokesEuler.NavierStokes.AxisOperators

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-! Inserting undifferentiated factors inside the regular radial inverse. -/

noncomputable section

namespace NavierStokes.AxisInverseFactors

open Finset Finset.Nat Set AxisWeightEstimates AxisCoefficientSpace AxisOperators
open scoped BigOperators Topology BoundedContinuousFunction

private local instance (I : Window) (ε : ℝ) : NormedAddCommGroup (AxisSpace I ε) := inferInstance
private local instance (I : Window) (ε : ℝ) : NormedSpace ℝ (AxisSpace I ε) := inferInstance

def degreeMultiplier (r n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) + r - 1)

/--
@isnad1 id=le.1h2v.s4.030d5c1fa58e from=translated src=- shape=c8a788b1 vocab=c3d431bd
-/
theorem degreeMultiplier_nonneg {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    0 ≤ degreeMultiplier r n := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hn : 0 ≤ (n : ℝ) := by positivity
  unfold degreeMultiplier
  exact mul_nonneg hn (by linarith)

/--
@isnad1 id=monotone.1h1v.s4.12e05b134772 from=translated src=- shape=b8038e13 vocab=a3a3b284
-/
theorem degreeMultiplier_mono {r : ℕ} (hr : 1 ≤ r) : Monotone (degreeMultiplier r) := by
  intro i n hin
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hi : 0 ≤ (i : ℝ) := by positivity
  have hn : (i : ℝ) ≤ n := by exact_mod_cast hin
  unfold degreeMultiplier
  nlinarith

/--
@isnad1 id=lt.2h2v.s5.08c679c2b28f from=translated src=- shape=868a7d8d vocab=2f688cae
-/
theorem degreeMultiplier_pos {r n : ℕ} (hr : 1 ≤ r) (hn : 0 < n) :
    0 < degreeMultiplier r n := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold degreeMultiplier
  exact mul_pos hn' (by linarith)

/--
@isnad1 id=eq.0h1v.s4.9915ba732f60 from=translated src=- shape=8fc7241c vocab=9b681c4c
-/
@[simp] theorem degreeMultiplier_zero (r : ℕ) : degreeMultiplier r 0 = 0 := by
  simp [degreeMultiplier]

/--
@isnad1 id=eq.0h2v.s4.74b711111176 from=translated src=- shape=893fc436 vocab=b0287046
-/
@[simp] theorem degreeMultiplier_succ (r n : ℕ) :
    degreeMultiplier r (n+1) = radialDivisor r n := by
  simp only [degreeMultiplier, radialDivisor, Nat.cast_add, Nat.cast_one]
  ring

/-- The harmless cutoff only makes the coefficient ratio bounded for
indices outside the convolution range.-/
def ratio (r n i : ℕ) : ℝ := degreeMultiplier r (min i n) / degreeMultiplier r n

/--
@isnad1 id=mem.1h3v.s5.95503951ce1b from=translated src=- shape=6916ea04 vocab=5beb9437
-/
theorem ratio_mem_Icc {r : ℕ} (hr : 1 ≤ r) (n i : ℕ) : ratio r n i ∈ Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (degreeMultiplier_nonneg hr _) (degreeMultiplier_nonneg hr _), ?_⟩
  by_cases hn : n = 0
  · simp [ratio, hn]
  · exact (div_le_one (degreeMultiplier_pos hr (Nat.pos_of_ne_zero hn))).mpr
      (degreeMultiplier_mono hr (min_le_right _ _))

/--
@isnad1 id=eq.1h3v.s5.4bf20dfd3fa6 from=translated src=- shape=d38d4484 vocab=5719e6fa
-/
theorem ratio_of_le (r n i : ℕ) (hi : i ≤ n) :
    ratio r n i = degreeMultiplier r i / degreeMultiplier r n := by
  simp only [ratio, min_eq_left hi]

def insertFamily (I : Window) (ε : ℝ) (r : ℕ) (A B : AxisSpace I ε)
    (n m : ℕ) (x : ℝ) : ℝ :=
  jetProduct (fun i k => ratio r n i * inputJet I ε A i k x)
    (fun j l => inputJet I ε B j l x) n m

/--
@isnad1 id=continuo.0h7v.s9.ddfc08f29138 from=translated src=- shape=92d796d6 vocab=9b21fa6a
-/
theorem insertFamily_continuous (I : Window) (ε : ℝ) (r : ℕ)
    (A B : AxisSpace I ε) (n m : ℕ) :
    ContinuousOn (insertFamily I ε r A B n m) I.interval := by
  change ContinuousOn (fun x => ∑ ij ∈ antidiagonal n,
    leibnizSum (fun k => ratio r n ij.1 * inputJet I ε A ij.1 k x)
      (fun l => inputJet I ε B ij.2 l x) m) I.interval
  apply continuousOn_finsetSum
  intro ij _
  apply continuousOn_leibnizSum I
  · intro k
    exact continuousOn_const.mul (continuous_jet I (weight ε) A.1 ij.1 k).continuousOn
  · intro k
    exact (continuous_jet I (weight ε) B.1 ij.2 k).continuousOn

/--
@isnad1 id=hasderiv.1h8v.s9.9f0db0620cdb from=translated src=- shape=b60195ee vocab=2ba81cbd
-/
theorem insertFamily_deriv (I : Window) (ε : ℝ) (r : ℕ)
    (A B : AxisSpace I ε) (n m : ℕ) (x : ℝ) (hx : x ∈ I.interval) :
    HasDerivWithinAt (insertFamily I ε r A B n m)
      (insertFamily I ε r A B n (m+1) x) I.interval x := by
  exact HasDerivWithinAt.fun_sum (u := antidiagonal n) (fun ij _ =>
    hasDerivWithinAt_leibnizSum I _ _
      (fun k y hy => (hasDerivWithinAt_jet I (weight ε) A ij.1 k hy).const_mul (ratio r n ij.1))
      (fun k y hy => hasDerivWithinAt_jet I (weight ε) B ij.2 k hy) m hx)

/--
@isnad1 id=le.2h8v.s10.6c5ccf1789f2 from=translated src=- shape=7ec74782 vocab=bc3aae3f
-/
theorem insertFamily_bound (I : Window) {ε : ℝ} (hε : 0 < ε)
    {r : ℕ} (hr : 1 ≤ r) (A B : AxisSpace I ε) (n m : ℕ) (x : ℝ) :
    |insertFamily I ε r A B n m x| ≤ (64 * ‖A‖ * ‖B‖) * weight ε n m := by
  apply jetProduct_bound hε (norm_nonneg A) (norm_nonneg B)
  · intro i k
    rw [abs_mul, abs_of_nonneg (ratio_mem_Icc hr n i).1]
    exact (mul_le_mul_of_nonneg_left (inputJet_bound I hε A i k x)
      (ratio_mem_Icc hr n i).1).trans
      (mul_le_of_le_one_left (mul_nonneg (norm_nonneg A) (weight_pos hε i k).le)
        (ratio_mem_Icc hr n i).2)
  · intro j k
    exact inputJet_bound I hε B j k x

/-- The first argument is an already inverted source. The second is
inserted before that inverse, with one algebra constant.-/
def insert (I : Window) {ε : ℝ} (hε : 0 < ε) (r : ℕ) (hr : 1 ≤ r)
    (A B : AxisSpace I ε) : AxisSpace I ε :=
  ofJetFamily I (weight ε) (weight_pos hε) (insertFamily I ε r A B)
    (insertFamily_continuous I ε r A B) (insertFamily_deriv I ε r A B)
    (64 * ‖A‖ * ‖B‖) (by positivity)
    (fun n m x _ => insertFamily_bound I hε hr A B n m x)

/--
@isnad1 id=le.2h5v.s11.209915f1d95c from=translated src=- shape=c41df14c vocab=af9db973
-/
theorem norm_insert_le (I : Window) {ε : ℝ} (hε : 0 < ε) (r : ℕ) (hr : 1 ≤ r)
    (A B : AxisSpace I ε) : ‖insert I hε r hr A B‖ ≤ 64 * ‖A‖ * ‖B‖ :=
  norm_ofJetFamily_le _ _ _ _ _ _ _ _ _

/--
@isnad1 id=eq.3h8v.s9.93715b6d6814 from=translated src=- shape=a2bd5589 vocab=42363ece
-/
theorem jet_insert (I : Window) {ε : ℝ} (hε : 0 < ε) (r : ℕ) (hr : 1 ≤ r)
    (A B : AxisSpace I ε) (n m : ℕ) {x : ℝ} (hx : x ∈ I.interval) :
    inputJet I ε (insert I hε r hr A B) n m x = insertFamily I ε r A B n m x := by
  unfold insert inputJet
  exact jet_ofJetFamily I (weight ε) (weight_pos hε) _ _ _ _ _ _ _ _ hx

/--
@isnad1 id=eq.3h7v.s9.e753bcbcb24b from=translated src=- shape=c1135a72 vocab=96060b26
-/
theorem coefficient_insert (I : Window) {ε : ℝ} (hε : 0 < ε) (r : ℕ) (hr : 1 ≤ r)
    (A B : AxisSpace I ε) (n : ℕ) {x : ℝ} (hx : x ∈ I.interval) :
    coefficient I (weight ε) (insert I hε r hr A B) n x =
      ∑ ij ∈ antidiagonal n, ratio r n ij.1 *
        coefficient I (weight ε) A ij.1 x * coefficient I (weight ε) B ij.2 x := by
  simpa only [insertFamily, jetProduct, antidiagonal_zero, Finset.sum_singleton,
    Nat.choose_zero_right, Nat.cast_one, one_mul, coefficient] using
      jet_insert I hε r hr A B n 0 hx

/-- Repeat insertion for any finite list of factors.-/
def insertFactors (I : Window) {ε : ℝ} (hε : 0 < ε) (r : ℕ) (hr : 1 ≤ r)
    (A : AxisSpace I ε) : List (AxisSpace I ε) → AxisSpace I ε
  | [] => A
  | B :: Bs => insertFactors I hε r hr (insert I hε r hr A B) Bs

/--
@isnad1 id=le.2h5v.s11.8e68e19f1ceb from=translated src=- shape=e0902a35 vocab=6e6fb82d
-/
theorem norm_insertFactors_le (I : Window) {ε : ℝ} (hε : 0 < ε) (r : ℕ) (hr : 1 ≤ r)
    (A : AxisSpace I ε) (Bs : List (AxisSpace I ε)) :
    ‖insertFactors I hε r hr A Bs‖ ≤ 64 ^ Bs.length * ‖A‖ * (Bs.map norm).prod := by
  induction Bs generalizing A with
  | nil => simp [insertFactors]
  | cons B Bs ih =>
      apply (ih (insert I hε r hr A B)).trans
      have hp : 0 ≤ (Bs.map norm).prod := by
        apply List.prod_nonneg
        intro a ha
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
        exact norm_nonneg v
      calc
        _ ≤ 64 ^ Bs.length * (64 * ‖A‖ * ‖B‖) * (Bs.map norm).prod :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_insert_le I hε r hr A B) (by positivity)) hp
        _ = _ := by simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ]; ring

/-- Recover the source coefficients by applying the radial differential
operator to a zero-constant inverse. These coefficients need not themselves
belong to the bounded axis space.-/
def recoveredSource (I : Window) (ε : ℝ) (r : ℕ) (A : AxisSpace I ε)
    (n : ℕ) (x : ℝ) : ℝ := radialDivisor r n * coefficient I (weight ε) A (n+1) x

/--
@isnad1 id=eq.3h6v.s9.e207a3101513 from=translated src=- shape=c09357f4 vocab=c7bd2535
-/
theorem coefficient_insert_zero (I : Window) {ε : ℝ} (hε : 0 < ε) (r : ℕ) (hr : 1 ≤ r)
    (A B : AxisSpace I ε) {x : ℝ} (hx : x ∈ I.interval) :
    coefficient I (weight ε) (insert I hε r hr A B) 0 x = 0 := by
  rw [coefficient_insert I hε r hr A B 0 hx]
  simp [ratio]

/-- Any established norm estimate, including omission of either derivative
or radial averaging, acquires the same one-constant-per-factor bound.
@isnad1 id=le.3h6v.s11.374c6fcd1b32 from=translated src=- shape=5b672323 vocab=6e6fb82d
-/
theorem norm_extra_factors_of_bound (I : Window) {ε : ℝ} (hε : 0 < ε) (r : ℕ) (hr : 1 ≤ r)
    (A : AxisSpace I ε) (Bs : List (AxisSpace I ε)) {K : ℝ} (hK : ‖A‖ ≤ K) :
    ‖insertFactors I hε r hr A Bs‖ ≤ 64 ^ Bs.length * K * (Bs.map norm).prod := by
  apply (norm_insertFactors_le I hε r hr A Bs).trans
  have hp : 0 ≤ (Bs.map norm).prod := by
    apply List.prod_nonneg
    intro a ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    exact norm_nonneg v
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by positivity)) hp

end NavierStokes.AxisInverseFactors
