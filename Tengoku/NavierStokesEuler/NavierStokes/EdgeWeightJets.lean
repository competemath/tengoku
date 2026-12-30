import Tengoku.NavierStokesEuler.NavierStokes.WeightedQuotients
import Tengoku.NavierStokesEuler.NavierStokes.ParametricFlatFactor

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Genuine derivative bounds for polynomially weighted Gaussian edges

The scalar derivative polynomials are the actual ones from `FlatCutoff`.
Compactness bounds the derivatives of the smooth coefficient; the full
Fréchet product rule then gives estimates for all joint derivative tensors.
-/

noncomputable section

open Set Function Filter Polynomial
open scoped BigOperators ContDiff Topology

namespace NavierStokes.EdgeWeightJets

/--
@isnad1 id=le.0h1v.s4.761521618c79 from=translated src=- shape=cc86371d vocab=fdc0aac7
-/
theorem nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

noncomputable def coefficientMass (p : ℝ[X]) : ℝ :=
  ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|

/--
@isnad1 id=le.0h1v.s3.4787b2f6deb6 from=translated src=- shape=b29cab32 vocab=8f6dfbe3
-/
theorem coefficientMass_nonneg (p : ℝ[X]) : 0 ≤ coefficientMass p :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

/--
@isnad1 id=le.2h3v.s6.63181689186d from=translated src=- shape=f1ce690e vocab=d2a4c0ee
-/
theorem polynomial_eval_bound (p : ℝ[X]) {x T : ℝ} (hT : 1 ≤ T) (hx : |x| ≤ T) :
    |p.eval x| ≤ coefficientMass p * T ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  calc
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i * x ^ i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * T ^ p.natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_pow]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (pow_le_pow_left₀ (abs_nonneg x) hx i).trans
        (pow_le_pow_right₀ hT (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    _ = _ := by rw [← Finset.sum_mul]; rfl

noncomputable def jetMass (c : ℝ) (p : ℝ[X]) (n : ℕ) : ℝ :=
  1 + ∑ i ∈ Finset.range (n + 1), coefficientMass (FlatCutoff.jetPolynomial c p i)

noncomputable def jetOrder (c : ℝ) (p : ℝ[X]) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (FlatCutoff.jetPolynomial c p i).natDegree

/--
@isnad1 id=lt.0h3v.s4.08a91d16a277 from=translated src=- shape=f2204f93 vocab=f88d3c90
-/
theorem jetMass_pos (c : ℝ) (p : ℝ[X]) (n : ℕ) : 0 < jetMass c p n := by
  have hs := Finset.sum_nonneg (s := Finset.range (n + 1))
    (fun i _ => coefficientMass_nonneg (FlatCutoff.jetPolynomial c p i))
  dsimp [jetMass]
  linarith

/--
@isnad1 id=le.1h4v.s4.319c1a87fad6 from=translated src=- shape=62c2dda4 vocab=df6441dc
-/
theorem jetMass_bound (c : ℝ) (p : ℝ[X]) {i n : ℕ} (hi : i ≤ n) :
    coefficientMass (FlatCutoff.jetPolynomial c p i) ≤ jetMass c p n := by
  have h := Finset.single_le_sum
    (fun j _ => coefficientMass_nonneg (FlatCutoff.jetPolynomial c p j))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  dsimp [jetMass]
  linarith

/--
@isnad1 id=le.1h4v.s4.094292e9865b from=translated src=- shape=112d108e vocab=9463d839
-/
theorem jetOrder_bound (c : ℝ) (p : ℝ[X]) {i n : ℕ} (hi : i ≤ n) :
    (FlatCutoff.jetPolynomial c p i).natDegree ≤ jetOrder c p n := by
  exact Finset.single_le_sum (f := fun k => (FlatCutoff.jetPolynomial c p k).natDegree)
    (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/--
@isnad1 id=ex.2h4v.s8.8b4c8184820f from=translated src=- shape=0b35de6d vocab=47bbdf42
-/
theorem polynomialEdge_jets_bound {c : ℝ} (hc : 0 < c) (p : ℝ[X]) (n : ℕ)
    {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ i ≤ n, ∀ x : ℝ, 0 < x → x ≤ d →
      ‖iteratedFDeriv ℝ i (FlatCutoff.polynomialEdge c p) x‖ ≤
        C * FlatCutoff.edge c x / x ^ N := by
  let M := jetMass c p n
  let N := jetOrder c p n
  refine ⟨M * (d + 1) ^ N, mul_pos (jetMass_pos c p n) (pow_pos (by linarith) _), N, ?_⟩
  intro i hi x hx hxd
  let T := max 1 x⁻¹
  have hT : 1 ≤ T := le_max_left _ _
  have hxi : |x⁻¹| ≤ T := by rw [abs_of_pos (inv_pos.mpr hx)]; exact le_max_right _ _
  have hscale : T ≤ (d + 1) / x := by
    apply max_le
    · apply (le_div_iff₀ hx).2
      linarith
    · apply (le_div_iff₀ hx).2
      rw [inv_mul_cancel₀ hx.ne']
      linarith
  have hpoly : |(FlatCutoff.jetPolynomial c p i).eval x⁻¹| ≤ M * T ^ N := by
    exact (polynomial_eval_bound _ hT hxi).trans
      (mul_le_mul (jetMass_bound c p hi)
        (pow_le_pow_right₀ hT (jetOrder_bound c p hi))
        (pow_nonneg (zero_le_one.trans hT) _) (jetMass_pos c p n).le)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    FlatCutoff.iteratedDeriv_polynomialEdge hc p i]
  simp only [FlatCutoff.polynomialEdge, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (FlatCutoff.edge_nonneg c x)]
  calc
    _ ≤ (M * T ^ N) * FlatCutoff.edge c x :=
      mul_le_mul_of_nonneg_right hpoly (FlatCutoff.edge_nonneg c x)
    _ ≤ (M * ((d + 1) / x) ^ N) * FlatCutoff.edge c x := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hT) hscale N)
          (jetMass_pos c p n).le) (FlatCutoff.edge_nonneg c x)
    _ = _ := by rw [div_pow]; ring

/--
@isnad1 id=eq.0h2v.s6.a7d032dc4726 from=translated src=- shape=5914f9c0 vocab=76e56aa2
-/
theorem edge_div_pow_eq_polynomial (c : ℝ) (j : ℕ) :
    (fun x => FlatCutoff.edge c x / x ^ j) =
      FlatCutoff.polynomialEdge c (X ^ j) := by
  rw [← FlatCutoff.polynomialEdge_one c, FlatCutoff.polynomialEdge_div_pow]
  simp only [one_mul]

/--
@isnad1 id=ex.2h4v.s8.5b5bb3f25f8c from=translated src=- shape=e340715e vocab=48498013
-/
theorem edge_div_pow_jets_bound {c : ℝ} (hc : 0 < c) (j n : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ i ≤ n, ∀ x : ℝ, 0 < x → x ≤ d →
      ‖iteratedFDeriv ℝ i (fun x => FlatCutoff.edge c x / x ^ j) x‖ ≤
        C * FlatCutoff.edge c x / x ^ N := by
  rw [edge_div_pow_eq_polynomial]
  exact polynomialEdge_jets_bound hc (X ^ j) n hd

section Joint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/--
@isnad1 id=ex.2h6v.s8.13871ecedd5c from=translated src=- shape=283e2a47 vocab=de885cf5
-/
theorem compact_coefficient_jets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : E × ℝ → F} (hB : ContDiff ℝ ∞ B) {S : Set E} (hS : IsCompact S)
    (n : ℕ) (d : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ≤ n, ∀ p ∈ S, ∀ x ∈ Icc (0 : ℝ) d,
      ‖iteratedFDeriv ℝ i B (p, x)‖ ≤ C := by
  have hb : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ S ×ˢ Icc (0 : ℝ) d,
      ‖iteratedFDeriv ℝ i B y‖ ≤ C := by
    intro i
    obtain ⟨C, hC⟩ := (hS.prod isCompact_Icc).exists_bound_of_continuousOn
      (hB.continuous_iteratedFDeriv (nat_le_infty i)).continuousOn
    exact ⟨max C 0, le_max_right _ _, fun y hy => (hC y hy).trans (le_max_left _ _)⟩
  choose C hC hbound using hb
  refine ⟨1 + ∑ i ∈ Finset.range (n + 1), C i, ?_, ?_⟩
  · have hs := Finset.sum_nonneg (s := Finset.range (n + 1)) (fun i _ => hC i)
    linarith
  · intro i hi p hp x hx
    have hs := Finset.single_le_sum (fun i _ => hC i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    exact (hbound i (p, x) ⟨hp, hx⟩).trans (by linarith)

noncomputable def weighted (c : ℝ) (j : ℕ) (B : E × ℝ → ℝ) (y : E × ℝ) : ℝ :=
  (FlatCutoff.edge c y.2 / y.2 ^ j) * B y

/--
@isnad1 id=contdiff.2h4v.s7.20fe4b9833ef from=translated src=- shape=271f8d4c vocab=abd2fba5
-/
theorem weighted_contDiff {c : ℝ} (hc : 0 < c) (j : ℕ) {B : E × ℝ → ℝ}
    (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (weighted c j B) :=
  ((FlatCutoff.edge_div_pow_contDiff hc j).comp contDiff_snd).mul hB

/--
@isnad1 id=eq.1h3v.s8.83e52f22f2e7 from=translated src=- shape=32bbbcd0 vocab=235065a4
-/
theorem edge_div_pow_iteratedFDeriv_zero {c : ℝ} (hc : 0 < c) (j n : ℕ) :
    iteratedFDeriv ℝ n (fun x => FlatCutoff.edge c x / x ^ j) 0 = 0 := by
  apply norm_eq_zero.mp
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, edge_div_pow_eq_polynomial,
    FlatCutoff.iteratedDeriv_polynomialEdge hc (X ^ j) n, FlatCutoff.polynomialEdge_zero, norm_zero]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/--
@isnad1 id=eq.1h5v.s5.034809353928 from=translated src=- shape=1c8b5a10 vocab=09fdb0c0
-/
theorem weighted_of_nonpos (c : ℝ) (j : ℕ) (B : E × ℝ → ℝ) {y : E × ℝ}
    (hy : y.2 ≤ 0) : weighted c j B y = 0 := by
  simp [weighted, FlatCutoff.edge_of_nonpos c hy]

end Joint

section MixedDerivatives

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def radialIterate (f : E × ℝ → ℝ) : ℕ → E × ℝ → ℝ
  | 0 => f
  | n + 1 => fun y => fderiv ℝ (radialIterate f n) y (0, 1)

/--
@isnad1 id=contdiff.1h3v.s7.4335c8f41374 from=translated src=- shape=f8c6d57c vocab=0f24427c
-/
theorem radialIterate_contDiff {f : E × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (radialIterate f n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
      exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

/--
@isnad1 id=eq.1h4v.s9.69bba7b73071 from=translated src=- shape=19b04807 vocab=f8d576d8
-/
theorem deriv_slice {f : E × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : E) (x : ℝ) :
    deriv (fun t => f (p, t)) x = fderiv ℝ f (p, x) (0, 1) := by
  have hpair : HasDerivAt (fun t : ℝ => (p, t)) (0, 1) x :=
    (hasDerivAt_const x p).prodMk (hasDerivAt_id x)
  exact ((hf.differentiable (by simp) (p, x)).hasFDerivAt.comp_hasDerivAt x hpair).deriv

/--
@isnad1 id=eq.1h5v.s6.37c4f6d07384 from=translated src=- shape=769fb8ce vocab=b2632edd
-/
theorem radialIterate_eq {f : E × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (p : E) (x : ℝ) :
    radialIterate f n (p, x) = iteratedDeriv n (fun t => f (p, t)) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv n (fun t => f (p, t)) = fun t => radialIterate f n (p, t) :=
        funext (fun t => (ih t).symm)
      rw [heq, deriv_slice (radialIterate_contDiff hf n)]
      rfl

/--
@isnad1 id=le.1h5v.s9.5cac84e95c70 from=translated src=- shape=55fb8a5a vocab=d67c14b2
-/
theorem norm_radialIterate_le {f : E × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (n m : ℕ) (y : E × ℝ) :
    ‖iteratedFDeriv ℝ m (radialIterate f n) y‖ ≤ ‖iteratedFDeriv ℝ (m + n) f y‖ := by
  induction n generalizing m with
  | zero => simp [radialIterate]
  | succ n ih =>
      have h := norm_iteratedFDeriv_clm_apply_const
        (c := ((0 : E), (1 : ℝ)))
        (((radialIterate_contDiff hf n).fderiv_right (by simp)).contDiffAt (x := y))
        (nat_le_infty m)
      have hn : ‖((0 : E), (1 : ℝ))‖ = 1 := by simp
      rw [hn, one_mul, norm_iteratedFDeriv_fderiv] at h
      have hi := ih (m + 1)
      rw [show m + 1 + n = m + (n + 1) by omega] at hi
      exact h.trans hi

end MixedDerivatives

section VectorCoefficients

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/--
@isnad1 id=ex.4h7v.s8.e01f24ddaac2 from=translated src=- shape=21a8d198 vocab=04058008
-/
theorem compact_coefficient_jets_on {B : E × ℝ → F} {V : Set (E × ℝ)}
    (hV : IsOpen V) (hB : ContDiffOn ℝ ∞ B V) {S : Set E} (hS : IsCompact S)
    (n : ℕ) (d : ℝ) (hSV : S ×ˢ Icc (0 : ℝ) d ⊆ V) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ≤ n, ∀ p ∈ S, ∀ x ∈ Icc (0 : ℝ) d,
      ‖iteratedFDeriv ℝ i B (p, x)‖ ≤ C := by
  have hb : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ S ×ˢ Icc (0 : ℝ) d,
      ‖iteratedFDeriv ℝ i B y‖ ≤ C := by
    intro i
    have hcont : ContinuousOn (iteratedFDeriv ℝ i B) V := by
      intro y hy
      have hi : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ i B) y :=
        (hB.contDiffAt (hV.mem_nhds hy)).iteratedFDeriv_right
          (WithTop.coe_le_coe.mpr le_top)
      exact hi.continuousAt.continuousWithinAt
    obtain ⟨C, hC⟩ := (hS.prod isCompact_Icc).exists_bound_of_continuousOn (hcont.mono hSV)
    exact ⟨max C 0, le_max_right _ _, fun y hy => (hC y hy).trans (le_max_left _ _)⟩
  choose C hC hbound using hb
  refine ⟨1 + ∑ i ∈ Finset.range (n + 1), C i, ?_, ?_⟩
  · have hs := Finset.sum_nonneg (s := Finset.range (n + 1)) (fun i _ => hC i)
    linarith
  · intro i hi p hp x hx
    have hs := Finset.single_le_sum (fun i _ => hC i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    exact (hbound i (p, x) ⟨hp, hx⟩).trans (by linarith)

end VectorCoefficients

section Products

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/--
@isnad1 id=eq.0h3v.s5.28c2729682f5 from=translated src=- shape=0847794a vocab=8550c223
-/
theorem edge_mul_edge (c d x : ℝ) :
    FlatCutoff.edge c x * FlatCutoff.edge d x = FlatCutoff.edge (c + d) x := by
  by_cases hx : x ≤ 0
  · simp [FlatCutoff.edge_of_nonpos _ hx]
  · have hp := lt_of_not_ge hx
    rw [FlatCutoff.edge_of_pos c hp, FlatCutoff.edge_of_pos d hp,
      FlatCutoff.edge_of_pos (c + d) hp, ← Real.exp_add]
    congr 1
    ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/--
@isnad1 id=eq.0h7v.s6.a4ab30ce50cd from=translated src=- shape=e85fbed5 vocab=30afe58f
-/
theorem weighted_mul (c d : ℝ) (j k : ℕ) (B D : E × ℝ → ℝ) :
    (fun y => weighted c j B y * weighted d k D y) =
      weighted (c + d) (j + k) (fun y => B y * D y) := by
  funext y
  simp only [weighted, pow_add]
  rw [show (FlatCutoff.edge c y.2 / y.2 ^ j * B y) *
      (FlatCutoff.edge d y.2 / y.2 ^ k * D y) =
      (FlatCutoff.edge c y.2 * FlatCutoff.edge d y.2) /
        (y.2 ^ j * y.2 ^ k) * (B y * D y) by ring]
  rw [edge_mul_edge]

/--
@isnad1 id=eq.1h3v.s5.bb2d47c19111 from=translated src=- shape=5f427d4d vocab=ce410e00
-/
theorem edge_pow (c x : ℝ) {k : ℕ} (hk : 0 < k) :
    FlatCutoff.edge c x ^ k = FlatCutoff.edge ((k : ℝ) * c) x := by
  by_cases hx : x ≤ 0
  · simp [FlatCutoff.edge_of_nonpos _ hx, hk.ne']
  · have hp := lt_of_not_ge hx
    rw [FlatCutoff.edge_of_pos c hp, FlatCutoff.edge_of_pos ((k : ℝ) * c) hp,
      ← Real.exp_natCast_mul]
    congr 1
    ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/--
@isnad1 id=eq.1h5v.s6.5e8f80c6ef61 from=translated src=- shape=47c0e8e5 vocab=ca2c0f50
-/
theorem weighted_pow (c : ℝ) (j : ℕ) (B : E × ℝ → ℝ) {k : ℕ} (hk : 0 < k) :
    (fun y => weighted c j B y ^ k) =
      weighted ((k : ℝ) * c) (j * k) (fun y => B y ^ k) := by
  funext y
  simp only [weighted, mul_pow, div_pow, edge_pow c y.2 hk, pow_mul]

end Products

end NavierStokes.EdgeWeightJets
