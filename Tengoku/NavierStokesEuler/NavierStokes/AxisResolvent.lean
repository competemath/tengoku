import Tengoku.NavierStokesEuler.NavierStokes.AxisCoefficientSpace
import Tengoku.NavierStokesEuler.NavierStokes.AxisOperators
import Tengoku.Seed.Analysis.Normed.Operator.ContinuousLinearMap
import Tengoku.Seed.Analysis.SpecificLimits.Normed
import Tengoku.Seed.Topology.Algebra.InfiniteSum.Ring
import Tengoku.Seed.Tactic.GCongr

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# The natural-axis resolvent from factorial decay of radial shifts

The inverse is constructed by a norm-convergent alternating series. No
small-operator-norm hypothesis is used. The generic Banach-ring lemmas isolate
the analytic implication of the factorial estimate from its radial proof.
-/

noncomputable section

namespace NavierStokes.AxisResolvent

open scoped BigOperators Topology
open Filter

private local instance (I : AxisCoefficientSpace.Window) (ε : ℝ) :
    NormedAddCommGroup (AxisCoefficientSpace.AxisSpace I ε) := inferInstance
private local instance (I : AxisCoefficientSpace.Window) (ε : ℝ) :
    NormedSpace ℝ (AxisCoefficientSpace.AxisSpace I ε) := inferInstance

/-- The majorant produced by `k` applications of the regular radial inverse.-/
def factorialMajorant (K : ℝ) (k : ℕ) : ℝ :=
  K ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))

/--
@isnad1 id=le.1h2v.s4.1d7f617b8d46 from=translated src=- shape=9141f3a7 vocab=b7e4e408
-/
theorem factorialMajorant_nonneg {K : ℝ} (hK : 0 ≤ K) (k : ℕ) :
    0 ≤ factorialMajorant K k := by
  unfold factorialMajorant
  positivity

/--
@isnad1 id=le.1h2v.s5.e960af677934 from=translated src=- shape=3d323f40 vocab=615f5172
-/
theorem factorialMajorant_le_exp_term {K : ℝ} (hK : 0 ≤ K) (k : ℕ) :
    factorialMajorant K k ≤ K ^ k / (k.factorial : ℝ) := by
  have hk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hk1 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (k + 1)
  apply div_le_div_of_nonneg_left (pow_nonneg hK k) hk
  nlinarith

/--
@isnad1 id=summable.1h1v.s4.0622360baaf1 from=translated src=- shape=2a9d7336 vocab=63031d67
-/
theorem summable_factorialMajorant {K : ℝ} (hK : 0 ≤ K) :
    Summable (factorialMajorant K) := by
  apply Summable.of_norm_bounded
    (Real.summable_pow_div_factorial K)
  intro k
  rw [Real.norm_eq_abs, abs_of_nonneg (factorialMajorant_nonneg hK k)]
  exact factorialMajorant_le_exp_term hK k

/--
@isnad1 id=eq.0h1v.s4.5a23bdfcb62a from=translated src=- shape=0e0c2bda vocab=f1f41254
-/
@[simp] theorem factorialMajorant_zero (K : ℝ) : factorialMajorant K 0 = 1 := by
  norm_num [factorialMajorant]

/--
@isnad1 id=eq.0h2v.s6.8e8250be09eb from=translated src=- shape=d67e311f vocab=e9d88c90
-/
theorem factorialMajorant_succ (K : ℝ) (k : ℕ) :
    factorialMajorant K (k + 1) =
      (K / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * factorialMajorant K k := by
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h₁ : (k : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (k : ℝ) + 2 ≠ 0 := by positivity
  simp only [factorialMajorant, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, pow_succ]
  field_simp ; ring

section RadialJets

open AxisWeightEstimates

/-- All parameter jets below a prescribed radial degree vanish.-/
def JetVanishesBelow (f : ℕ → ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ n, n < k → ∀ m, f n m = 0

/--
@isnad1 id=jetvanis.1h3v.s4.4450775061e2 from=translated src=- shape=aed49c15 vocab=2765fe96
-/
theorem jetProduct_vanishesBelow_right (f g : ℕ → ℕ → ℝ) (k : ℕ)
    (hg : JetVanishesBelow g k) : JetVanishesBelow (jetProduct f g) k := by
  intro n hn m
  unfold jetProduct
  apply Finset.sum_eq_zero
  intro ij hij
  apply Finset.sum_eq_zero
  intro kl _
  have hij' := Finset.mem_antidiagonal.mp hij
  rw [hg ij.2 (by omega) kl.2, mul_zero]

/--
@isnad1 id=jetvanis.1h2v.s5.ff17e5995ba2 from=translated src=- shape=4f7068b3 vocab=2cb84771
-/
theorem regularInverseJet_vanishesBelow (f : ℕ → ℕ → ℝ) (k : ℕ)
    (hf : JetVanishesBelow f k) :
    JetVanishesBelow (regularInverseJet 2 f) (k + 1) := by
  intro n hn m
  cases n with
  | zero => rfl
  | succ n =>
      change f n m / radialDivisor 2 n = 0
      rw [hf n (by omega) m, zero_div]

/--
@isnad1 id=le.1h2v.s4.98f06f577621 from=translated src=- shape=9a5766d3 vocab=a50e14a1
-/
theorem radialDivisor_two_mono {k n : ℕ} (hkn : k ≤ n) :
    radialDivisor 2 k ≤ radialDivisor 2 n := by
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  unfold radialDivisor
  norm_num
  gcongr

/-- A radial inverse has a better norm bound on profiles whose first `k`
radial coefficients vanish. This is the source of the two factorials.
@isnad1 id=le.4h6v.s7.4ef9ce762168 from=translated src=- shape=ac7d50c9 vocab=930e1e03
-/
theorem regularInverseJet_bound_on_order {ε F : ℝ} (hε : 0 < ε) (hF : 0 ≤ F)
    (f : ℕ → ℕ → ℝ) (k : ℕ) (hz : JetVanishesBelow f k)
    (hf : ∀ n m, |f n m| ≤ F * weight ε n m) (n m : ℕ) :
    |regularInverseJet 2 f n m| ≤
      (80 / radialDivisor 2 k) * F * weight ε n m := by
  have hd : 0 < radialDivisor 2 k := radialDivisor_pos (by norm_num) k
  cases n with
  | zero =>
      simp only [regularInverseJet, abs_zero]
      exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hd.le) hF)
        (weight_pos hε 0 m).le
  | succ n =>
      by_cases hn : n < k
      · simp only [regularInverseJet, hz n hn m, zero_div, abs_zero]
        exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hd.le) hF)
          (weight_pos hε (n + 1) m).le
      · have hkn : k ≤ n := by omega
        rw [regularInverseJet, abs_div,
          abs_of_pos (radialDivisor_pos (by norm_num : 1 ≤ 2) n)]
        calc
          |f n m| / radialDivisor 2 n ≤ |f n m| / radialDivisor 2 k :=
            div_le_div_of_nonneg_left (abs_nonneg _) hd (radialDivisor_two_mono hkn)
          _ ≤ (F * weight ε n m) / radialDivisor 2 k :=
            div_le_div_of_nonneg_right (hf n m) hd.le
          _ ≤ (F * (80 * weight ε (n + 1) m)) / radialDivisor 2 k :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (weight_radial_shift hε n m) hF) hd.le
          _ = _ := by ring

end RadialJets

section BanachRing

variable {R : Type*} [NormedRing R]

/--
@isnad1 id=eq.0h3v.s6.4a4208b37494 from=translated src=- shape=d572c408 vocab=991fe6f2
-/
theorem norm_neg_pow_eq (Q : R) (k : ℕ) : ‖(-Q) ^ k‖ = ‖Q ^ k‖ := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_pow]
  · rw [hk.neg_pow, norm_neg]

/-- The alternating series itself, as an element of the ambient Banach ring.-/
def alternatingResolvent (Q : R) : R := ∑' k : ℕ, (-Q) ^ k

/-- A summable geometric family gives an exact left inverse, even when the
norm of its ratio is not less than one.
@isnad1 id=eq.1h2v.s7.5b7878089ee8 from=translated src=- shape=de175068 vocab=579a021a
-/
theorem one_sub_mul_tsum_pow {Q : R} (hs : Summable (fun k : ℕ => Q ^ k)) :
    (1 - Q) * (∑' k : ℕ, Q ^ k) = 1 := by
  have h := hs.hasSum.mul_left (1 - Q)
  refine tendsto_nhds_unique h.tendsto_sum_nat ?_
  have hz : Tendsto (fun k : ℕ => 1 - Q ^ k) atTop (𝓝 (1 : R)) := by
    simpa using tendsto_const_nhds.sub hs.tendsto_atTop_zero
  convert! ← hz using 1
  funext k
  rw [← mul_neg_geom_sum, Finset.mul_sum]

/-- The same convergent series is also a right inverse in a possibly
noncommutative ring.
@isnad1 id=eq.1h2v.s7.499f2e381953 from=translated src=- shape=dcc28ad3 vocab=579a021a
-/
theorem tsum_pow_mul_one_sub {Q : R} (hs : Summable (fun k : ℕ => Q ^ k)) :
    (∑' k : ℕ, Q ^ k) * (1 - Q) = 1 := by
  have h := hs.hasSum.mul_right (1 - Q)
  refine tendsto_nhds_unique h.tendsto_sum_nat ?_
  have hz : Tendsto (fun k : ℕ => 1 - Q ^ k) atTop (𝓝 (1 : R)) := by
    simpa using tendsto_const_nhds.sub hs.tendsto_atTop_zero
  convert! ← hz using 1
  funext k
  rw [← geom_sum_mul_neg, Finset.sum_mul]

/--
@isnad1 id=summable.2h3v.s6.e7af610240b7 from=translated src=- shape=af09d4c1 vocab=04213cb6
-/
theorem summable_norm_neg_pow_of_factorial_bound (Q : R) {K : ℝ} (hK : 0 ≤ K)
    (hQ : ∀ k : ℕ, ‖Q ^ k‖ ≤ factorialMajorant K k) :
    Summable (fun k : ℕ => ‖(-Q) ^ k‖) := by
  apply Summable.of_norm_bounded (summable_factorialMajorant hK)
  intro k
  simpa only [norm_norm, norm_neg_pow_eq] using hQ k

variable [CompleteSpace R]

/--
@isnad1 id=summable.2h3v.s6.66447da01145 from=translated src=- shape=3299e05e vocab=6f4c8247
-/
theorem summable_neg_pow_of_factorial_bound (Q : R) {K : ℝ} (hK : 0 ≤ K)
    (hQ : ∀ k : ℕ, ‖Q ^ k‖ ≤ factorialMajorant K k) :
    Summable (fun k : ℕ => (-Q) ^ k) :=
  (summable_norm_neg_pow_of_factorial_bound Q hK hQ).of_norm

/--
@isnad1 id=hassum.2h3v.s7.a132b859a3f0 from=translated src=- shape=206f119b vocab=f58d5427
-/
theorem hasSum_alternatingResolvent (Q : R) {K : ℝ} (hK : 0 ≤ K)
    (hQ : ∀ k : ℕ, ‖Q ^ k‖ ≤ factorialMajorant K k) :
    HasSum (fun k : ℕ => (-Q) ^ k) (alternatingResolvent Q) :=
  (summable_neg_pow_of_factorial_bound Q hK hQ).hasSum

/--
@isnad1 id=eq.2h3v.s7.cf41908aaf18 from=translated src=- shape=1c8353d9 vocab=226cb99c
-/
theorem one_add_mul_alternatingResolvent (Q : R) {K : ℝ} (hK : 0 ≤ K)
    (hQ : ∀ k : ℕ, ‖Q ^ k‖ ≤ factorialMajorant K k) :
    (1 + Q) * alternatingResolvent Q = 1 := by
  simpa only [alternatingResolvent, sub_neg_eq_add] using
    one_sub_mul_tsum_pow (summable_neg_pow_of_factorial_bound Q hK hQ)

/--
@isnad1 id=eq.2h3v.s7.d80b4e765f15 from=translated src=- shape=8af1921f vocab=226cb99c
-/
theorem alternatingResolvent_mul_one_add (Q : R) {K : ℝ} (hK : 0 ≤ K)
    (hQ : ∀ k : ℕ, ‖Q ^ k‖ ≤ factorialMajorant K k) :
    alternatingResolvent Q * (1 + Q) = 1 := by
  simpa only [alternatingResolvent, sub_neg_eq_add] using
    tsum_pow_mul_one_sub (summable_neg_pow_of_factorial_bound Q hK hQ)

omit [CompleteSpace R] in
/--
@isnad1 id=le.2h3v.s6.5e19936aa552 from=translated src=- shape=48b8d7ce vocab=5345d075
-/
theorem norm_alternatingResolvent_le (Q : R) {K : ℝ} (hK : 0 ≤ K)
    (hQ : ∀ k : ℕ, ‖Q ^ k‖ ≤ factorialMajorant K k) :
    ‖alternatingResolvent Q‖ ≤ ∑' k : ℕ, factorialMajorant K k := by
  apply (norm_tsum_le_tsum_norm
    (summable_norm_neg_pow_of_factorial_bound Q hK hQ)).trans
  apply Summable.tsum_le_tsum
    (fun k => by simpa only [norm_neg_pow_eq] using hQ k)
    (summable_norm_neg_pow_of_factorial_bound Q hK hQ)
    (summable_factorialMajorant hK)

end BanachRing

section BanachOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Iteration through the radial-degree filtration gives a factorial bound
for the actual operator powers. No bound less than one is assumed.
@isnad1 id=le.2h7v.s9.c143e657058d from=translated src=- shape=07e7ea40 vocab=44b3758b
-/
theorem pow_bound_of_filtration (Q : E →L[ℝ] E) (P : ℕ → E → Prop)
    {K : ℝ} (hK : 0 ≤ K) (hzero : ∀ x, P 0 x)
    (hstep : ∀ k x, P k x → P (k + 1) (Q x))
    (hbound : ∀ k x, P k x →
      ‖Q x‖ ≤ (K / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * ‖x‖) :
    ∀ k : ℕ, ‖Q ^ k‖ ≤ factorialMajorant K k := by
  have hp : ∀ k x, P k ((Q ^ k) x) ∧
      ‖(Q ^ k) x‖ ≤ factorialMajorant K k * ‖x‖ := by
    intro k
    induction k with
    | zero =>
        intro x
        simpa using And.intro (hzero x) (le_refl ‖x‖)
    | succ k ih =>
        intro x
        rw [pow_succ', _root_.mul_apply_eq_comp]
        refine ⟨hstep k _ (ih x).1, ?_⟩
        calc
          ‖Q ((Q ^ k) x)‖ ≤
              (K / (((k : ℝ) + 1) * ((k : ℝ) + 2))) * ‖(Q ^ k) x‖ :=
            hbound k _ (ih x).1
          _ ≤ (K / (((k : ℝ) + 1) * ((k : ℝ) + 2))) *
              (factorialMajorant K k * ‖x‖) :=
            mul_le_mul_of_nonneg_left (ih x).2 (by positivity)
          _ = factorialMajorant K (k + 1) * ‖x‖ := by
            rw [factorialMajorant_succ]
            ring
  intro k
  exact ContinuousLinearMap.opNorm_le_bound _ (factorialMajorant_nonneg hK k)
    (fun x => (hp k x).2)

/-- Pointwise form of the inverse equation used in the nonlinear fixed-point map.
@isnad1 id=eq.2h4v.s10.7dd5ed9577e6 from=translated src=- shape=46e9a2a2 vocab=95a89082
-/
theorem one_add_apply_alternatingResolvent (Q : E →L[ℝ] E) {K : ℝ} (hK : 0 ≤ K)
    (hQ : ∀ k : ℕ, ‖Q ^ k‖ ≤ factorialMajorant K k) (x : E) :
    (1 + Q) (alternatingResolvent Q x) = x := by
  have h := congrArg (fun T : E →L[ℝ] E => T x)
    (one_add_mul_alternatingResolvent Q hK hQ)
  simpa only [_root_.mul_apply_eq_comp, _root_.one_apply_eq_self] using h

/--
@isnad1 id=eq.2h4v.s10.5ff7b7bad4af from=translated src=- shape=0a6e289a vocab=95a89082
-/
theorem alternatingResolvent_apply_one_add (Q : E →L[ℝ] E) {K : ℝ} (hK : 0 ≤ K)
    (hQ : ∀ k : ℕ, ‖Q ^ k‖ ≤ factorialMajorant K k) (x : E) :
    alternatingResolvent Q ((1 + Q) x) = x := by
  have h := congrArg (fun T : E →L[ℝ] E => T x)
    (alternatingResolvent_mul_one_add Q hK hQ)
  simpa only [_root_.mul_apply_eq_comp, _root_.one_apply_eq_self] using h

/--
@isnad1 id=eq.2h4v.s9.fa054fccbfd4 from=translated src=- shape=a24f6204 vocab=95a89082
-/
theorem alternatingResolvent_equation (Q : E →L[ℝ] E) {K : ℝ} (hK : 0 ≤ K)
    (hQ : ∀ k : ℕ, ‖Q ^ k‖ ≤ factorialMajorant K k) (x : E) :
    alternatingResolvent Q x + Q (alternatingResolvent Q x) = x := by
  simpa only [_root_.add_apply, _root_.one_apply_eq_self] using
    one_add_apply_alternatingResolvent Q hK hQ x

/-- The inverse gives the unique solution of the integrated linear equation.
@isnad1 id=eq.3h5v.s9.78d41bf46839 from=translated src=- shape=f9c28bd4 vocab=95a89082
-/
theorem alternatingResolvent_unique (Q : E →L[ℝ] E) {K : ℝ} (hK : 0 ≤ K)
    (hQ : ∀ k : ℕ, ‖Q ^ k‖ ≤ factorialMajorant K k)
    {x b : E} (hx : x + Q x = b) : x = alternatingResolvent Q b := by
  calc
    x = alternatingResolvent Q ((1 + Q) x) :=
      (alternatingResolvent_apply_one_add Q hK hQ x).symm
    _ = alternatingResolvent Q b := by
      exact congrArg (fun y => alternatingResolvent Q y)
        (by simpa only [_root_.add_apply, _root_.one_apply_eq_self] using hx)

/-- Both continuous directions are constructed explicitly from the series.-/
def oneAddEquiv (Q : E →L[ℝ] E) {K : ℝ} (hK : 0 ≤ K)
    (hQ : ∀ k : ℕ, ‖Q ^ k‖ ≤ factorialMajorant K k) : E ≃L[ℝ] E where
  toLinearEquiv :=
    { (1 + Q).toLinearMap with
      invFun := fun x => alternatingResolvent Q x
      left_inv := alternatingResolvent_apply_one_add Q hK hQ
      right_inv := one_add_apply_alternatingResolvent Q hK hQ }
  continuous_toFun := (1 + Q).continuous
  continuous_invFun := (alternatingResolvent Q).continuous

end BanachOperators

section AxisOperators

open AxisCoefficientSpace AxisWeightEstimates

/-- Radial order in the actual compatible coefficient space.-/
def AxisVanishesBelow (I : Window) (ε : ℝ) (A : AxisSpace I ε) (k : ℕ) : Prop :=
  ∀ x : I.interval, JetVanishesBelow (fun n m => jet I (weight ε) A.1 n m x) k

/--
@isnad1 id=le.1h6v.s10.12b390579d13 from=translated src=- shape=59688ebb vocab=788f6d59
-/
theorem axis_abs_jet_le (I : Window) {ε : ℝ} (hε : 0 < ε)
    (A : AxisSpace I ε) (n m : ℕ) (x : ℝ) :
    |jet I (weight ε) A.1 n m x| ≤ ‖A‖ * weight ε n m := by
  simpa only [abs_of_pos (weight_pos hε n m), mul_comm] using
    abs_jet_le I (weight ε) A n m x

/--
@isnad1 id=le.3h4v.s10.c7053c623aca from=translated src=- shape=e8cc58f6 vocab=788f6d59
-/
theorem axis_norm_le_of_jet_bound (I : Window) {ε C : ℝ} (hε : 0 < ε)
    (A : AxisSpace I ε) (hC : 0 ≤ C)
    (hA : ∀ n m (x : I.interval), |jet I (weight ε) A.1 n m x| ≤ C * weight ε n m) :
    ‖A‖ ≤ C := by
  apply (axisSpace_norm_le_iff I hε A C hC).2
  intro n m x
  rw [iteratedDerivWithin_coefficient I (weight ε) A n m x.property]
  exact (div_le_iff₀ (weight_pos hε n m)).2 (hA n m x)

/-- The concrete jet identity for `(1/2) J₂ Mχ`. This records the operation,
not any inverse or spectral property. It allows the estimate to be applied to
any compatible construction of the two bounded operators.-/
def IsAxisLinearOperator (I : Window) (ε : ℝ) (χ : AxisSpace I ε)
    (Q : AxisSpace I ε →L[ℝ] AxisSpace I ε) : Prop :=
  ∀ A n m (x : I.interval),
    jet I (weight ε) (Q A).1 n m x = (1 / 2 : ℝ) *
      regularInverseJet 2
        (jetProduct (fun i j => jet I (weight ε) χ.1 i j x)
          (fun i j => jet I (weight ε) A.1 i j x)) n m

/--
@isnad1 id=axisvani.2h6v.s12.d43d456220f8 from=translated src=- shape=9a2ed34e vocab=ba18cdbf
-/
theorem axisLinearOperator_increases_order (I : Window) {ε : ℝ}
    (χ : AxisSpace I ε) (Q : AxisSpace I ε →L[ℝ] AxisSpace I ε)
    (hQ : IsAxisLinearOperator I ε χ Q) (k : ℕ) (A : AxisSpace I ε)
    (hA : AxisVanishesBelow I ε A k) : AxisVanishesBelow I ε (Q A) (k + 1) := by
  intro x n hn m
  change jet I (weight ε) (Q A).1 n m x = 0
  rw [hQ A n m x]
  have hz := regularInverseJet_vanishesBelow
    (jetProduct (fun i j => jet I (weight ε) χ.1 i j x)
      (fun i j => jet I (weight ε) A.1 i j x)) k
    (jetProduct_vanishesBelow_right
      (fun i j => jet I (weight ε) χ.1 i j x)
      (fun i j => jet I (weight ε) A.1 i j x) k (hA x))
  rw [hz n hn m, mul_zero]

/--
@isnad1 id=le.3h6v.s13.68d806198268 from=translated src=- shape=9efb8122 vocab=d915f2c5
-/
theorem axisLinearOperator_bound_on_order (I : Window) {ε : ℝ} (hε : 0 < ε)
    (χ : AxisSpace I ε) (Q : AxisSpace I ε →L[ℝ] AxisSpace I ε)
    (hQ : IsAxisLinearOperator I ε χ Q) (k : ℕ) (A : AxisSpace I ε)
    (hA : AxisVanishesBelow I ε A k) :
    ‖Q A‖ ≤ (2560 * ‖χ‖ / radialDivisor 2 k) * ‖A‖ := by
  have hd : 0 < radialDivisor 2 k := radialDivisor_pos (by norm_num) k
  apply axis_norm_le_of_jet_bound I hε (Q A) (by positivity)
  intro n m x
  let f : ℕ → ℕ → ℝ := fun i j => jet I (weight ε) χ.1 i j x
  let g : ℕ → ℕ → ℝ := fun i j => jet I (weight ε) A.1 i j x
  have hp : ∀ i j, |jetProduct f g i j| ≤
      (64 * ‖χ‖ * ‖A‖) * weight ε i j :=
    jetProduct_bound hε (norm_nonneg χ) (norm_nonneg A) f g
      (fun i j => axis_abs_jet_le I hε χ i j x)
      (fun i j => axis_abs_jet_le I hε A i j x)
  have hz : JetVanishesBelow (jetProduct f g) k :=
    jetProduct_vanishesBelow_right f g k (hA x)
  have hj := regularInverseJet_bound_on_order hε
    (show 0 ≤ 64 * ‖χ‖ * ‖A‖ by positivity) (jetProduct f g) k hz hp n m
  rw [hQ A n m x, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  change (1 / 2 : ℝ) * |regularInverseJet 2 (jetProduct f g) n m| ≤ _
  calc
    (1 / 2 : ℝ) * |regularInverseJet 2 (jetProduct f g) n m| ≤
        (1 / 2 : ℝ) * ((80 / radialDivisor 2 k) *
          (64 * ‖χ‖ * ‖A‖) * weight ε n m) :=
      mul_le_mul_of_nonneg_left hj (by norm_num)
    _ = _ := by ring

/-- The actual weighted radial estimate: any operator with the stated
`(1/2) J₂ Mχ` coefficients has factorial-decaying powers. The multiplier may
even depend on the radial variable; the natural-axis multiplier is a special case.
@isnad1 id=le.2h5v.s13.eb3cfd535776 from=translated src=- shape=7177e6ba vocab=6a76cf78
-/
theorem axisLinearOperator_pow_bound (I : Window) {ε : ℝ} (hε : 0 < ε)
    (χ : AxisSpace I ε) (Q : AxisSpace I ε →L[ℝ] AxisSpace I ε)
    (hQ : IsAxisLinearOperator I ε χ Q) :
    ∀ k : ℕ, ‖Q ^ k‖ ≤ factorialMajorant (2560 * ‖χ‖) k := by
  apply pow_bound_of_filtration Q (fun k A => AxisVanishesBelow I ε A k)
    (by positivity)
  · intro A x n hn
    omega
  · exact axisLinearOperator_increases_order I χ Q hQ
  · intro k A hA
    simpa only [radialDivisor, Nat.cast_ofNat] using
      axisLinearOperator_bound_on_order I hε χ Q hQ k A hA

/--
@isnad1 id=eq.2h5v.s14.dbddcf3bb46a from=translated src=- shape=5e45207e vocab=9264140f
-/
theorem axisLinearOperator_resolvent_equation (I : Window) {ε : ℝ} (hε : 0 < ε)
    (χ : AxisSpace I ε) (Q : AxisSpace I ε →L[ℝ] AxisSpace I ε)
    (hQ : IsAxisLinearOperator I ε χ Q) (A : AxisSpace I ε) :
    alternatingResolvent Q A + Q (alternatingResolvent Q A) = A :=
  alternatingResolvent_equation Q (by positivity)
    (axisLinearOperator_pow_bound I hε χ Q hQ) A

/-- The exact bounded operator in the natural angular equation.-/
def naturalOperator (I : Window) {ε : ℝ} (hε : 0 < ε) (χ : AxisSpace I ε) :
    AxisSpace I ε →L[ℝ] AxisSpace I ε :=
  (1 / 2 : ℝ) • ((AxisOperators.regularInverse I hε 2 (by norm_num)).comp
    (AxisOperators.product I hε χ))

/--
@isnad1 id=isaxisli.1h3v.s8.3a8317375df4 from=translated src=- shape=2abfbcf3 vocab=08940a4b
-/
theorem naturalOperator_isAxisLinearOperator (I : Window) {ε : ℝ} (hε : 0 < ε)
    (χ : AxisSpace I ε) : IsAxisLinearOperator I ε χ (naturalOperator I hε χ) := by
  intro A n m x
  simp only [naturalOperator, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    Submodule.coe_smul, jet_smul]
  cases n with
  | zero =>
      have hz := AxisOperators.jet_regularInverse_zero I hε 2 (by norm_num)
        (AxisOperators.product I hε χ A) m x.property
      dsimp only [AxisOperators.inputJet] at hz
      rw [hz]
      rfl
  | succ n =>
      have hs := AxisOperators.jet_regularInverse_succ I hε 2 (by norm_num)
        (AxisOperators.product I hε χ A) n m x.property
      have hp := AxisOperators.jet_product I hε χ A n m x.property
      dsimp only [AxisOperators.inputJet] at hs hp
      rw [hs, hp]
      rfl

/-- The operator norm has factorial decay with an explicit constant.
@isnad1 id=le.1h4v.s13.0d5683a95059 from=translated src=- shape=46caab54 vocab=26d5dd0f
-/
theorem naturalOperator_pow_bound (I : Window) {ε : ℝ} (hε : 0 < ε)
    (χ : AxisSpace I ε) (k : ℕ) :
    ‖naturalOperator I hε χ ^ k‖ ≤ factorialMajorant (2560 * ‖χ‖) k :=
  axisLinearOperator_pow_bound I hε χ _ (naturalOperator_isAxisLinearOperator I hε χ) k

/-- The linear resolvent used in the nonlinear natural-axis contraction.-/
def naturalResolvent (I : Window) {ε : ℝ} (hε : 0 < ε) (χ : AxisSpace I ε) :
    AxisSpace I ε →L[ℝ] AxisSpace I ε := alternatingResolvent (naturalOperator I hε χ)

/--
@isnad1 id=le.1h3v.s11.82c6b3990bcb from=translated src=- shape=9877610e vocab=4e9067d6
-/
theorem naturalResolvent_norm_le (I : Window) {ε : ℝ} (hε : 0 < ε)
    (χ : AxisSpace I ε) :
    ‖naturalResolvent I hε χ‖ ≤ ∑' k : ℕ, factorialMajorant (2560 * ‖χ‖) k :=
  norm_alternatingResolvent_le _ (by positivity) (naturalOperator_pow_bound I hε χ)

/--
@isnad1 id=eq.1h4v.s13.ec9c3bdb1589 from=translated src=- shape=5f90b81e vocab=8cfecaca
-/
theorem naturalResolvent_equation (I : Window) {ε : ℝ} (hε : 0 < ε)
    (χ A : AxisSpace I ε) :
    naturalResolvent I hε χ A + naturalOperator I hε χ (naturalResolvent I hε χ A) = A :=
  alternatingResolvent_equation _ (by positivity) (naturalOperator_pow_bound I hε χ) A

/-- In particular, the reference angular profile is obtained by applying this
map to the constant coefficient representing `1`.-/
def naturalEquationEquiv (I : Window) {ε : ℝ} (hε : 0 < ε) (χ : AxisSpace I ε) :
    AxisSpace I ε ≃L[ℝ] AxisSpace I ε :=
  oneAddEquiv _ (by positivity) (naturalOperator_pow_bound I hε χ)

end AxisOperators

end NavierStokes.AxisResolvent

end
