import Tengoku.NavierStokesEuler.NavierStokes.FlatCutoff
import Tengoku.NavierStokesEuler.NavierStokes.FlatZeroExtension
import Tengoku.Seed.Analysis.Calculus.ContDiff.Bounds
import Tengoku.Seed.Analysis.Calculus.IteratedDeriv.Lemmas
import Tengoku.Seed.Analysis.SpecialFunctions.Pow.Deriv
import Tengoku.Seed.Analysis.SpecialFunctions.Sqrt

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Square roots and signed quotients from weighted derivative bounds

The estimates use genuine Fréchet derivatives. A normalization used in a
pointwise estimate is constant in the differentiation variable: no regularity
of the quotient by a variable flat weight is assumed.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff BigOperators

namespace NavierStokes.WeightedQuotients

/--
@isnad1 id=le.0h1v.s4.761521618c79 from=translated src=- shape=cc86371d vocab=fdc0aac7
-/
theorem nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

noncomputable def rpowCoeff (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => rpowCoeff p n * (p - (n : ℝ))

def coeffBound (p : ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), |rpowCoeff p k|) + 1

/--
@isnad1 id=le.0h2v.s4.0ba7ba6b5ac0 from=translated src=- shape=25b8bdde vocab=1ab4e329
-/
theorem coeffBound_nonneg (p : ℝ) (n : ℕ) : 0 ≤ coeffBound p n := by
  unfold coeffBound
  positivity

/--
@isnad1 id=le.1h3v.s4.b082d0a87043 from=translated src=- shape=3db35071 vocab=42128133
-/
theorem abs_coeff_le (p : ℝ) {i n : ℕ} (hi : i ≤ n) : |rpowCoeff p i| ≤ coeffBound p n := by
  have him : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  have hs : |rpowCoeff p i| ≤ ∑ k ∈ Finset.range (n + 1), |rpowCoeff p k| :=
    Finset.single_le_sum (f := fun k => |rpowCoeff p k|) (fun k _ => abs_nonneg _) him
  exact hs.trans (le_add_of_nonneg_right zero_le_one)

/--
@isnad1 id=le.3h2v.s5.5b25f796d212 from=translated src=- shape=da784f87 vocab=dfb0fd99
-/
theorem sqrt_le_of_bounds {B t : ℝ} (hB : 1 ≤ B) (ht : 0 ≤ t) (hu : t ≤ B) :
    Real.sqrt t ≤ B := by
  have hs := Real.sq_sqrt ht
  have hsn := Real.sqrt_nonneg t
  nlinarith

/--
@isnad1 id=le.3h2v.s6.9e402283b2d3 from=translated src=- shape=0bbb2d34 vocab=210cda99
-/
theorem half_power_bound {B t : ℝ} (hB : 1 ≤ B) (ht : 0 < t) (hu : t ≤ B) :
    t ^ (1 / 2 : ℝ) ≤ B := by
  rw [← Real.sqrt_eq_rpow]
  exact sqrt_le_of_bounds hB ht.le hu

/--
@isnad1 id=le.3h2v.s6.9071eb95de56 from=translated src=- shape=5dcfee81 vocab=2f446c0f
-/
theorem neg_half_power_bound {B t : ℝ} (hB : 1 ≤ B) (ht : 0 < t) (hi : t⁻¹ ≤ B) :
    t ^ (-(1 / 2 : ℝ)) ≤ B := by
  rw [Real.rpow_neg ht.le, ← Real.inv_rpow ht.le, ← Real.sqrt_eq_rpow]
  exact sqrt_le_of_bounds hB (inv_nonneg.mpr ht.le) hi

section Frechet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The local-open form of the genuine Fréchet chain-rule estimate.
@isnad1 id=le.8h9v.s9.6e8b6a9abbb4 from=translated src=- shape=a8cf5715 vocab=722fa79f
-/
theorem comp_jet_bound {f : E → ℝ} {g : ℝ → ℝ} {s : Set E} {t : Set ℝ}
    (hs : IsOpen s) (ht : IsOpen t) (hf : ContDiffOn ℝ ∞ f s)
    (hg : ContDiffOn ℝ ∞ g t) (hmap : MapsTo f s t) {x : E} (hx : x ∈ s)
    (n : ℕ) {C D : ℝ}
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * D ^ n := by
  have h := norm_iteratedFDerivWithin_comp_le hg hf (nat_le_infty n)
    ht.uniqueDiffOn hs.uniqueDiffOn hmap hx
    (by
      intro i hi
      rw [iteratedFDerivWithin_of_isOpen i ht (hmap hx)]
      exact hC i hi)
    (by
      intro i hi hin
      rw [iteratedFDerivWithin_of_isOpen i hs hx]
      exact hD i hi hin)
  simpa only [iteratedFDerivWithin_of_isOpen n hs hx] using h

/--
@isnad1 id=eq.1h5v.s8.e4379473967c from=translated src=- shape=faedc3e9 vocab=07262357
-/
theorem norm_jet_const_mul {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (c : ℝ) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => c * f y) x‖ = |c| * ‖iteratedFDeriv ℝ n f x‖ := by
  have he : iteratedFDeriv ℝ n (fun y => c * f y) x = c • iteratedFDeriv ℝ n f x := by
    simpa only [smul_eq_mul] using
      iteratedFDeriv_const_smul_apply' (a := c) (hf.of_le (nat_le_infty n))
  rw [he]
  exact norm_smul c (iteratedFDeriv ℝ n f x)

/-- The multiplier here is a fixed scalar at the point being estimated.-/
def normalizeAt (w : ℝ) (f : E → ℝ) : E → ℝ := fun y => w⁻¹ * f y

/--
@isnad1 id=le.5h7v.s8.f0ab3159738c from=translated src=- shape=8f1de93b vocab=612bd2ec
-/
theorem normalized_jet_bound {g : E → ℝ} {s : Set E} (hs : IsOpen s)
    (hg : ContDiffOn ℝ ∞ g s) {x : E} (hx : x ∈ s) {w B : ℝ} (hw : 0 < w)
    (n : ℕ) (hjet : ‖iteratedFDeriv ℝ n g x‖ ≤ w * B) :
    ‖iteratedFDeriv ℝ n (normalizeAt w g) x‖ ≤ B := by
  change ‖iteratedFDeriv ℝ n (fun y => w⁻¹ * g y) x‖ ≤ B
  rw [norm_jet_const_mul (hg.contDiffAt (hs.mem_nhds hx)),
    abs_of_pos (inv_pos.mpr hw)]
  have h := mul_le_mul_of_nonneg_left hjet (inv_pos.mpr hw).le
  simpa only [← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul] using h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/--
@isnad1 id=lt.3h5v.s6.45dc9d97e127 from=translated src=- shape=359ce5fc vocab=65a2f673
-/
theorem normalized_pos {g : E → ℝ} {s : Set E} {w : ℝ} (hw : 0 < w)
    (hg : ∀ x ∈ s, 0 < g x) {x : E} (hx : x ∈ s) : 0 < normalizeAt w g x :=
  mul_pos (inv_pos.mpr hw) (hg x hx)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/--
@isnad1 id=and.6h6v.s6.2f6b8b07eb4f from=translated src=- shape=228669ae vocab=f78874e7
-/
theorem normalized_bounds {g : E → ℝ} {s : Set E} {w B : ℝ} (hw : 0 < w) (hB : 1 ≤ B)
    (hg : ∀ x ∈ s, 0 < g x) {x : E} (hx : x ∈ s)
    (hlo : w / B ≤ g x) (hhi : g x ≤ w * B) :
    normalizeAt w g x ≤ B ∧ (normalizeAt w g x)⁻¹ ≤ B := by
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  constructor
  · have h := mul_le_mul_of_nonneg_left hhi (inv_pos.mpr hw).le
    simpa only [normalizeAt, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul] using h
  · apply (inv_le_iff_one_le_mul₀ (normalized_pos hw hg hx)).2
    have hm := (div_le_iff₀ hBpos).mp hlo
    have h := mul_le_mul_of_nonneg_left hm (inv_pos.mpr hw).le
    simpa only [normalizeAt, mul_left_comm, mul_comm, inv_mul_cancel₀ hw.ne', mul_inv_cancel₀ hw.ne',
      mul_assoc, one_mul] using h

/--
@isnad1 id=contdiff.1h4v.s6.901a25f63779 from=translated src=- shape=e3688bb5 vocab=00a6bd68
-/
theorem normalized_contDiffOn {g : E → ℝ} {s : Set E} (hg : ContDiffOn ℝ ∞ g s) (w : ℝ) :
    ContDiffOn ℝ ∞ (normalizeAt w g) s := contDiffOn_const.mul hg

/--
@isnad1 id=eq.1h5v.s7.b4975d841574 from=translated src=- shape=7e86fe65 vocab=e2ee25bb
-/
theorem jet_congr {f g : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] g) (n : ℕ) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  simp only [← iteratedFDerivWithin_univ]
  exact (h.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq h.eq_of_nhds n

omit [NormedSpace ℝ E] in
/-- Actual powers separate from a fixed positive rescaling on the given open domain.
@isnad1 id=eventual.4h6v.s7.2b47f696dd9c from=translated src=- shape=0c8e5ff2 vocab=a45650f7
-/
theorem rpow_rescale_eventually {g : E → ℝ} {s : Set E} (hs : IsOpen s)
    (hpos : ∀ x ∈ s, 0 < g x) {x : E} (hx : x ∈ s) {w : ℝ} (hw : 0 < w) (p : ℝ) :
    (fun y => g y ^ p) =ᶠ[𝓝 x] (fun y => w ^ p * (normalizeAt w g y) ^ p) := by
  filter_upwards [hs.mem_nhds hx] with y hy
  rw [← Real.mul_rpow hw.le (normalized_pos hw hpos hy).le]
  congr 1
  simp only [normalizeAt, ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]

def orderBound (p : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), k.factorial * coeffBound p k

/--
@isnad1 id=le.0h2v.s4.9e5ce0abdce6 from=translated src=- shape=25b8bdde vocab=2a051586
-/
theorem orderBound_nonneg (p : ℝ) (n : ℕ) : 0 ≤ orderBound p n := by
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (Nat.cast_nonneg _) (coeffBound_nonneg p k)

/--
@isnad1 id=le.1h3v.s5.983ed2995db8 from=translated src=- shape=a1ff108e vocab=84987e77
-/
theorem orderBound_le (p : ℝ) {i n : ℕ} (hi : i ≤ n) :
    i.factorial * coeffBound p i ≤ orderBound p n := by
  exact Finset.single_le_sum (f := fun k => (k.factorial : ℝ) * coeffBound p k)
    (fun k _ => mul_nonneg (Nat.cast_nonneg _) (coeffBound_nonneg p k))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

def chooseSum (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)

/--
@isnad1 id=le.0h1v.s3.d90033d7d0a9 from=translated src=- shape=b9369acb vocab=4531daa6
-/
theorem chooseSum_nonneg (n : ℕ) : 0 ≤ chooseSum n := by
  unfold chooseSum
  positivity

/-- A common bound for each input jet yields the usual Leibniz bound.
@isnad1 id=le.8h8v.s9.705e9adb20a9 from=translated src=- shape=bc09f475 vocab=20bded4f
-/
theorem mul_jets_bound {f g : E → ℝ} {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) {x : E} (hx : x ∈ s)
    (n : ℕ) {C D : ℝ} (hC : 0 ≤ C) (_hD : 0 ≤ D)
    (hfj : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ C)
    (hgj : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ D) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ chooseSum n * C * D := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg hs.uniqueDiffOn hx (nat_le_infty n)
  simp only [iteratedFDerivWithin_of_isOpen _ hs hx] at h
  apply h.trans
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C * D := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
      gcongr
      · exact hfj i hin
      · exact hgj (n - i) (Nat.sub_le _ _)
    _ = chooseSum n * C * D := by rw [← Finset.sum_mul, ← Finset.sum_mul]; rfl

omit [NormedSpace ℝ E] in
/--
@isnad1 id=eventual.4h6v.s7.618717affa08 from=translated src=- shape=4f9dc93f vocab=277a799e
-/
theorem signed_rescale_eventually {g r : E → ℝ} {s : Set E} (hs : IsOpen s)
    (hpos : ∀ x ∈ s, 0 < g x) {x : E} (hx : x ∈ s) {w : ℝ} (hw : 0 < w) :
    (fun y => r y / (2 * Real.sqrt (g y))) =ᶠ[𝓝 x]
      (fun y => (Real.sqrt w / 2) *
        (normalizeAt w r y * (normalizeAt w g y) ^ (-(1 / 2 : ℝ)))) := by
  filter_upwards [hs.mem_nhds hx] with y hy
  have hG := normalized_pos hw hpos hy
  have hsq : Real.sqrt (g y) = Real.sqrt w * Real.sqrt (normalizeAt w g y) := by
    rw [← Real.sqrt_mul hw.le]
    congr 1
    simp only [normalizeAt, ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]
  have hR : r y = w * normalizeAt w r y := by
    simp only [normalizeAt, ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]
  rw [Real.rpow_neg hG.le, ← Real.sqrt_eq_rpow]
  have hwroot := Real.sq_sqrt hw.le
  calc
    _ = (Real.sqrt w) ^ 2 * normalizeAt w r y /
        (2 * (Real.sqrt w * Real.sqrt (normalizeAt w g y))) := by rw [hwroot, ← hR, ← hsq]
    _ = _ := by
      field_simp [(Real.sqrt_pos.mpr hw).ne', (Real.sqrt_pos.mpr hG).ne']

end Frechet

section PolynomialControl

variable {X : Type*}

/-- An upper bound with a fixed finite power of each allowed large scale.
The controlled function need not have any regularity.-/
def PolyBound (s : Set X) (S T : X → ℝ) (f : X → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ K N : ℕ, ∀ x ∈ s, f x ≤ C * S x ^ K * T x ^ N

variable {s : Set X} {S T f g : X → ℝ}

/--
@isnad1 id=polyboun.2h6v.s5.e7687db55ff5 from=translated src=- shape=59a7501d vocab=0de6e862
-/
theorem PolyBound.mono (hf : PolyBound s S T f) (h : ∀ x ∈ s, g x ≤ f x) :
    PolyBound s S T g := by
  obtain ⟨C, hC, K, N, hb⟩ := hf
  exact ⟨C, hC, K, N, fun x hx => (h x hx).trans (hb x hx)⟩

/--
@isnad1 id=polyboun.0h4v.s4.dec6983dca17 from=translated src=- shape=7f2d6041 vocab=765318df
-/
theorem polyBound_one : PolyBound s S T (fun _ => 1) := by
  exact ⟨1, le_rfl, 0, 0, by simp⟩

/--
@isnad1 id=polyboun.0h4v.s4.d496f875132d from=translated src=- shape=7f2d6041 vocab=765318df
-/
theorem polyBound_zero : PolyBound s S T (fun _ => 0) :=
  polyBound_one.mono (by intro x hx; norm_num)

/--
@isnad1 id=polyboun.4h6v.s6.59b6a00d69a6 from=translated src=- shape=4ab6bfad vocab=c6e24c77
-/
theorem PolyBound.add (hS : ∀ x ∈ s, 1 ≤ S x) (hT : ∀ x ∈ s, 1 ≤ T x)
    (hf : PolyBound s S T f) (hg : PolyBound s S T g) :
    PolyBound s S T (fun x => f x + g x) := by
  obtain ⟨C, hC, K, N, hb⟩ := hf
  obtain ⟨D, hD, L, M, hd⟩ := hg
  refine ⟨C + D, by linarith, K + L, N + M, ?_⟩
  intro x hx
  have hS0 := zero_le_one.trans (hS x hx)
  have hT0 := zero_le_one.trans (hT x hx)
  have hk : S x ^ K ≤ S x ^ (K + L) := pow_le_pow_right₀ (hS x hx) (Nat.le_add_right _ _)
  have hl : S x ^ L ≤ S x ^ (K + L) := pow_le_pow_right₀ (hS x hx) (Nat.le_add_left _ _)
  have hn : T x ^ N ≤ T x ^ (N + M) := pow_le_pow_right₀ (hT x hx) (Nat.le_add_right _ _)
  have hm : T x ^ M ≤ T x ^ (N + M) := pow_le_pow_right₀ (hT x hx) (Nat.le_add_left _ _)
  calc
    _ ≤ C * S x ^ K * T x ^ N + D * S x ^ L * T x ^ M := add_le_add (hb x hx) (hd x hx)
    _ ≤ C * S x ^ (K + L) * T x ^ (N + M) + D * S x ^ (K + L) * T x ^ (N + M) := by
      apply add_le_add
      · gcongr
      · gcongr
    _ = _ := by ring

/--
@isnad1 id=polyboun.3h7v.s6.0823c7d3f3fd from=translated src=- shape=913c2d70 vocab=a569e39a
-/
theorem PolyBound.sum {ι : Type*} (u : Finset ι) (F : ι → X → ℝ)
    (hS : ∀ x ∈ s, 1 ≤ S x) (hT : ∀ x ∈ s, 1 ≤ T x)
    (hF : ∀ i ∈ u, PolyBound s S T (F i)) :
    PolyBound s S T (fun x => ∑ i ∈ u, F i x) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (polyBound_zero (s := s) (S := S) (T := T))
  | @insert i u hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hF i (Finset.mem_insert_self _ _)).add hS hT
        (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)))

/--
@isnad1 id=polyboun.4h6v.s6.f8014c2b2625 from=translated src=- shape=6cd82255 vocab=f6a2fe54
-/
theorem PolyBound.pow (_hS : ∀ x ∈ s, 1 ≤ S x) (_hT : ∀ x ∈ s, 1 ≤ T x)
    (hf : PolyBound s S T f) (hf0 : ∀ x ∈ s, 0 ≤ f x) (k : ℕ) :
    PolyBound s S T (fun x => f x ^ k) := by
  obtain ⟨C, hC, K, N, hb⟩ := hf
  refine ⟨C ^ k, one_le_pow₀ hC, K * k, N * k, ?_⟩
  intro x hx
  calc
    _ ≤ (C * S x ^ K * T x ^ N) ^ k := pow_le_pow_left₀ (hf0 x hx) (hb x hx) k
    _ = _ := by simp only [mul_pow, pow_mul]

/--
@isnad1 id=polyboun.4h6v.s6.6b0b31ebf3fb from=translated src=- shape=f7eedbae vocab=487cc49d
-/
theorem PolyBound.const_mul (hS : ∀ x ∈ s, 1 ≤ S x) (hT : ∀ x ∈ s, 1 ≤ T x)
    (hf : PolyBound s S T f) {a : ℝ} (ha : 0 ≤ a) :
    PolyBound s S T (fun x => a * f x) := by
  obtain ⟨C, hC, K, N, hb⟩ := hf
  refine ⟨(a + 1) * C, ?_, K, N, ?_⟩
  · nlinarith
  · intro x hx
    have hm : 0 ≤ C * S x ^ K * T x ^ N :=
      mul_nonneg (mul_nonneg (zero_le_one.trans hC)
        (pow_nonneg (zero_le_one.trans (hS x hx)) _))
        (pow_nonneg (zero_le_one.trans (hT x hx)) _)
    calc
      _ ≤ a * (C * S x ^ K * T x ^ N) := mul_le_mul_of_nonneg_left (hb x hx) ha
      _ ≤ (a + 1) * (C * S x ^ K * T x ^ N) := by nlinarith
      _ = _ := by ring

end PolynomialControl

section WeightedJets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite envelope of the input jets and the positive denominator lower bound.
This function is never differentiated.-/
def envelope (w g r : E → ℝ) (n : ℕ) (x : E) : ℝ :=
  1 + w x / g x + ∑ i ∈ Finset.range (n + 1),
    (‖iteratedFDeriv ℝ i g x‖ / w x + ‖iteratedFDeriv ℝ i r x‖ / w x)

/--
@isnad1 id=and.2h6v.s8.19715db80f85 from=translated src=- shape=0e229d29 vocab=0a09fc97
-/
theorem envelope_bounds {w g r : E → ℝ} {x : E} (hw : 0 < w x) (hg : 0 < g x) (n : ℕ) :
    1 ≤ envelope w g r n x ∧ w x / envelope w g r n x ≤ g x ∧
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ w x * envelope w g r n x) ∧
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i r x‖ ≤ w x * envelope w g r n x) := by
  have hterm (i : ℕ) : 0 ≤ ‖iteratedFDeriv ℝ i g x‖ / w x +
      ‖iteratedFDeriv ℝ i r x‖ / w x := by positivity
  have hsum : 0 ≤ ∑ i ∈ Finset.range (n + 1),
      (‖iteratedFDeriv ℝ i g x‖ / w x + ‖iteratedFDeriv ℝ i r x‖ / w x) :=
    Finset.sum_nonneg (fun i _ => hterm i)
  have hB : 1 ≤ envelope w g r n x := by
    dsimp only [envelope]
    have hfrac : 0 ≤ w x / g x := (div_pos hw hg).le
    linarith
  have hlow : w x / g x ≤ envelope w g r n x := by
    dsimp only [envelope]
    linarith
  have hlow' : w x / envelope w g r n x ≤ g x := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hB)).2
    simpa only [mul_comm] using (div_le_iff₀ hg).mp hlow
  have hi (i : ℕ) (hin : i ≤ n) :
      ‖iteratedFDeriv ℝ i g x‖ / w x + ‖iteratedFDeriv ℝ i r x‖ / w x ≤
        envelope w g r n x := by
    have ht := Finset.single_le_sum
      (f := fun i => ‖iteratedFDeriv ℝ i g x‖ / w x + ‖iteratedFDeriv ℝ i r x‖ / w x)
      (fun i _ => hterm i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))
    dsimp only [envelope]
    have hlo : 0 ≤ w x / g x := (div_pos hw hg).le
    linarith
  refine ⟨hB, hlow', ?_, ?_⟩
  · intro i hin
    have hnonneg : 0 ≤ ‖iteratedFDeriv ℝ i r x‖ / w x := by positivity
    have h : ‖iteratedFDeriv ℝ i g x‖ / w x ≤ envelope w g r n x := by linarith [hi i hin]
    simpa only [mul_comm] using (div_le_iff₀ hw).mp h
  · intro i hin
    have hnonneg : 0 ≤ ‖iteratedFDeriv ℝ i g x‖ / w x := by positivity
    have h : ‖iteratedFDeriv ℝ i r x‖ / w x ≤ envelope w g r n x := by linarith [hi i hin]
    simpa only [mul_comm] using (div_le_iff₀ hw).mp h

/--
@isnad1 id=polyboun.5h8v.s8.4667b6f791ac from=translated src=- shape=faa752f5 vocab=b4b710bc
-/
theorem envelope_polyBound {s : Set E} {S T w g r : E → ℝ}
    (hS : ∀ x ∈ s, 1 ≤ S x) (hT : ∀ x ∈ s, 1 ≤ T x)
    (hlower : PolyBound s S T (fun x => w x / g x))
    (hg : ∀ n, PolyBound s S T (fun x => ‖iteratedFDeriv ℝ n g x‖ / w x))
    (hr : ∀ n, PolyBound s S T (fun x => ‖iteratedFDeriv ℝ n r x‖ / w x)) (n : ℕ) :
    PolyBound s S T (envelope w g r n) := by
  apply PolyBound.add hS hT (PolyBound.add hS hT polyBound_one hlower)
  exact PolyBound.sum (Finset.range (n + 1)) _ hS hT
    (fun i _ => PolyBound.add hS hT (hg i) (hr i))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- An explicit weighted lower estimate supplies the reciprocal envelope.
This assumption is pointwise, with no normalized smooth factor.
@isnad1 id=polyboun.5h9v.s7.c16f08871ab7 from=translated src=- shape=c90b6c86 vocab=2ae2b52c
-/
theorem polyBound_of_lower {s : Set E} {S T w g : E → ℝ}
    (hS : ∀ x ∈ s, 1 ≤ S x) (hT : ∀ x ∈ s, 1 ≤ T x)
    (hg : ∀ x ∈ s, 0 < g x) {c₀ : ℝ} (hc₀ : 0 < c₀) (K N : ℕ)
    (hlower : ∀ x ∈ s, c₀ * w x / (S x ^ K * T x ^ N) ≤ g x) :
    PolyBound s S T (fun x => w x / g x) := by
  refine ⟨c₀⁻¹ + 1, by have := inv_pos.mpr hc₀; linarith, K, N, ?_⟩
  intro x hx
  have hP : 0 < S x ^ K * T x ^ N :=
    mul_pos (pow_pos (zero_lt_one.trans_le (hS x hx)) _)
      (pow_pos (zero_lt_one.trans_le (hT x hx)) _)
  have h := (div_le_iff₀ hP).mp (hlower x hx)
  apply (div_le_iff₀ (hg x hx)).2
  calc
    w x = c₀⁻¹ * (c₀ * w x) := by rw [← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul]
    _ ≤ c₀⁻¹ * (g x * (S x ^ K * T x ^ N)) :=
      mul_le_mul_of_nonneg_left h (inv_pos.mpr hc₀).le
    _ ≤ (c₀⁻¹ + 1) * (g x * (S x ^ K * T x ^ N)) := by
      exact mul_le_mul_of_nonneg_right (by linarith) (mul_pos (hg x hx) hP).le
    _ = _ := by ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Convert the usual weighted upper inequality to the envelope notation.
@isnad1 id=polyboun.5h9v.s7.4ed20794481b from=translated src=- shape=a93c617c vocab=2ae2b52c
-/
theorem polyBound_of_weighted {s : Set E} {S T w F : E → ℝ}
    (hS : ∀ x ∈ s, 1 ≤ S x) (hT : ∀ x ∈ s, 1 ≤ T x)
    (hw : ∀ x ∈ s, 0 < w x) {C : ℝ} (hC : 0 ≤ C) (K N : ℕ)
    (hbound : ∀ x ∈ s, F x ≤ C * S x ^ K * T x ^ N * w x) :
    PolyBound s S T (fun x => F x / w x) := by
  refine ⟨C + 1, by linarith, K, N, ?_⟩
  intro x hx
  apply ((div_le_iff₀ (hw x hx)).mpr (hbound x hx)).trans
  have hP : 0 ≤ S x ^ K * T x ^ N :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (hS x hx)) _)
      (pow_nonneg (zero_le_one.trans (hT x hx)) _)
  nlinarith

end WeightedJets

section GaussianEdge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev edgeStrip (U : Set E) : Set (E × ℝ) := U ×ˢ Ioo 0 1

/-- All full derivative tensors satisfy an exponential weight times fixed
powers of the allowed scale and inverse edge distance.-/
def WeightedJets (c : ℝ) (U : Set E) (S : E × ℝ → ℝ) (f : E × ℝ → ℝ) : Prop :=
  ∀ n : ℕ, PolyBound (edgeStrip U) S (fun p => p.2⁻¹)
    (fun p => ‖iteratedFDeriv ℝ n f p‖ / FlatCutoff.edge c p.2)

/-- An external scale may vary with parameters, but is locally bounded at
the edge. Any fixed `S ≥ 1` satisfies this condition.-/
def LocallyBoundedScale (U : Set E) (S : E × ℝ → ℝ) : Prop :=
  ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∃ M : ℝ, 1 ≤ M ∧
    ∀ y ∈ V ∩ U, ∀ δ ∈ Ioo (0 : ℝ) 1, S (y, δ) ≤ M

omit [NormedSpace ℝ E] in
/--
@isnad1 id=locallyb.1h3v.s4.f975622511cc from=translated src=- shape=298cea53 vocab=4e761812
-/
theorem locallyBoundedScale_const (U : Set E) {S : ℝ} (hS : 1 ≤ S) :
    LocallyBoundedScale U (fun _ => S) := by
  intro x hx
  exact ⟨univ, univ_mem, S, hS, by simp⟩

/--
@isnad1 id=eq.0h2v.s4.582411a9c9c5 from=translated src=- shape=523b9e3d vocab=edb341ed
-/
theorem sqrt_edge (c δ : ℝ) : Real.sqrt (FlatCutoff.edge c δ) = FlatCutoff.edge (c / 2) δ := by
  by_cases hδ : δ ≤ 0
  · simp [FlatCutoff.edge_of_nonpos c hδ, FlatCutoff.edge_of_nonpos (c / 2) hδ]
  · have hp : 0 < δ := lt_of_not_ge hδ
    rw [FlatCutoff.edge_of_pos c hp, FlatCutoff.edge_of_pos (c / 2) hp, ← Real.exp_half]
    congr 1
    ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/--
@isnad1 id=le.1h3v.s5.346e05de639b from=translated src=- shape=7ff92dc8 vocab=c3e68010
-/
theorem inverse_distance_one_le {U : Set E} {p : E × ℝ} (hp : p ∈ edgeStrip U) :
    1 ≤ p.2⁻¹ := (one_le_inv₀ hp.2.1).mpr hp.2.2.le

/-- The hypotheses are inequalities for the input's actual derivatives.
@isnad1 id=weighted.2h5v.s8.9c521ea18acc from=translated src=- shape=b971bd8d vocab=b762b9f5
-/
theorem WeightedJets.of_bounds {c : ℝ} {U : Set E} {S : E × ℝ → ℝ} {f : E × ℝ → ℝ}
    (hS : ∀ p ∈ edgeStrip U, 1 ≤ S p)
    (h : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ K N : ℕ, ∀ p ∈ edgeStrip U,
      ‖iteratedFDeriv ℝ n f p‖ ≤ C * S p ^ K * FlatCutoff.edge c p.2 / p.2 ^ N) :
    WeightedJets c U S f := by
  intro n
  obtain ⟨C, hC, K, N, hb⟩ := h n
  apply polyBound_of_weighted hS (fun p hp => inverse_distance_one_le hp)
    (fun p hp => FlatCutoff.edge_pos c hp.2.1) hC K N
  intro p hp
  convert! hb p hp using 1
  simp only [div_eq_mul_inv, inv_pow]
  ring

/--
@isnad1 id=localgau.3h5v.s6.231b45f5dc79 from=translated src=- shape=3a39b7cf vocab=dd05674f
-/
theorem WeightedJets.localGaussian {c : ℝ} {U : Set E} {S f : E × ℝ → ℝ}
    (hS : ∀ p ∈ edgeStrip U, 1 ≤ S p) (hscale : LocallyBoundedScale U S)
    (hf : WeightedJets c U S f) : FlatZeroExtension.LocalGaussianJets c U f := by
  intro n x hx
  obtain ⟨C, hC, K, N, hb⟩ := hf n
  obtain ⟨V, hV, M, hM, hm⟩ := hscale x hx
  refine ⟨V, hV, C * M ^ K,
    mul_nonneg (zero_le_one.trans hC) (pow_nonneg (zero_le_one.trans hM) _), N, ?_⟩
  intro y hy δ hδ
  have hp : (y, δ) ∈ edgeStrip U := ⟨hy.2, hδ⟩
  have he := FlatCutoff.edge_pos c hδ.1
  have hbase : 0 ≤ S (y, δ) := zero_le_one.trans (hS _ hp)
  have hδinv : 0 ≤ δ⁻¹ := (inv_pos.mpr hδ.1).le
  calc
    ‖iteratedFDeriv ℝ n f (y, δ)‖ ≤
        (C * S (y, δ) ^ K * (δ⁻¹) ^ N) * FlatCutoff.edge c δ :=
      (div_le_iff₀ he).mp (hb (y, δ) hp)
    _ ≤ (C * M ^ K * (δ⁻¹) ^ N) * FlatCutoff.edge c δ := by
      gcongr
      exact hm y hy δ hδ
    _ = C * M ^ K * FlatCutoff.edge c δ / δ ^ N := by
      simp only [div_eq_mul_inv, inv_pow]
      ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/--
@isnad1 id=eq.2h4v.s6.a16564cf42ea from=translated src=- shape=5c8799c3 vocab=fe3b3068
-/
theorem zeroExtension_sqrt_sq {U : Set E} {g : E × ℝ → ℝ}
    (hpos : ∀ p ∈ U ×ˢ Ioi (0 : ℝ), 0 < g p) {p : E × ℝ} (hp : p.1 ∈ U) :
    (FlatZeroExtension.zeroExtension (fun p => Real.sqrt (g p)) p) ^ 2 =
      FlatZeroExtension.zeroExtension g p := by
  by_cases hδ : 0 < p.2
  · simp only [FlatZeroExtension.zeroExtension_of_pos _ hδ]
    exact Real.sq_sqrt (hpos p ⟨hp, hδ⟩).le
  · simp only [FlatZeroExtension.zeroExtension_of_nonpos _ (le_of_not_gt hδ), zero_pow (by decide : 2 ≠ 0)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/--
@isnad1 id=eq.2h5v.s7.c42ffaf2a219 from=translated src=- shape=488961a8 vocab=67770831
-/
theorem zeroExtension_signed_identity {U : Set E} {g r : E × ℝ → ℝ}
    (hpos : ∀ p ∈ U ×ˢ Ioi (0 : ℝ), 0 < g p) {p : E × ℝ} (hp : p.1 ∈ U) :
    2 * FlatZeroExtension.zeroExtension (fun p => Real.sqrt (g p)) p *
      FlatZeroExtension.zeroExtension (fun p => r p / (2 * Real.sqrt (g p))) p =
      FlatZeroExtension.zeroExtension r p := by
  by_cases hδ : 0 < p.2
  · simp only [FlatZeroExtension.zeroExtension_of_pos _ hδ]
    field_simp [(Real.sqrt_pos.mpr (hpos p ⟨hp, hδ⟩)).ne']
  · simp only [FlatZeroExtension.zeroExtension_of_nonpos _ (le_of_not_gt hδ), mul_zero]

end GaussianEdge

end NavierStokes.WeightedQuotients
