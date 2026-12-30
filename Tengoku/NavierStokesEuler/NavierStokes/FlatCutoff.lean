import Tengoku.Seed.Analysis.SpecialFunctions.SmoothTransition
import Tengoku.Seed.Analysis.Calculus.IteratedDeriv.Defs
import Tengoku.Seed.Tactic.FieldSimp
import Tengoku.Seed.Tactic.Linarith
import Tengoku.Seed.Tactic.Ring

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# A concrete smooth exponential-flat edge

For `c > 0`, this file constructs the actual function `exp (-c / x^2)` on
`x > 0`, extended by zero on `x ≤ 0`. The proof works with polynomial multiples
in `x⁻¹`, an explicit family closed under differentiation. It establishes
smoothness, vanishing derivatives, and smooth inverse-power quotients.

These facts concern this scalar edge function, not the manuscript's stress
factorization, PDE estimates, or asserted smooth force extension.
-/

noncomputable section

open Filter Topology Polynomial

namespace NavierStokes.FlatCutoff

/-- The one-sided Gaussian-flat edge used as a scalar model in Section 4.6.-/
def edge (c x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else Real.exp (-c / x ^ 2)

/--
@isnad1 id=eq.1h2v.s4.77c248b11728 from=translated src=- shape=e9a6ab2b vocab=4197abb4
-/
theorem edge_of_nonpos (c : ℝ) {x : ℝ} (hx : x ≤ 0) : edge c x = 0 := by
  simp [edge, hx]

/--
@isnad1 id=eq.0h1v.s4.722aa4e605e2 from=translated src=- shape=1d838610 vocab=1a0db13e
-/
@[simp] theorem edge_zero (c : ℝ) : edge c 0 = 0 := edge_of_nonpos c le_rfl

/--
@isnad1 id=eq.1h2v.s5.403f0fccaf23 from=translated src=- shape=959c617c vocab=9034d3ec
-/
theorem edge_of_pos (c : ℝ) {x : ℝ} (hx : 0 < x) :
    edge c x = Real.exp (-c / x ^ 2) := by
  simp [edge, not_le_of_gt hx]

/--
@isnad1 id=le.0h2v.s4.6b56404575e2 from=translated src=- shape=a120b2a8 vocab=4197abb4
-/
theorem edge_nonneg (c x : ℝ) : 0 ≤ edge c x := by
  by_cases hx : x ≤ 0
  · simp [edge, hx]
  · rw [edge, ite_eq_right hx]
    exact (Real.exp_pos _).le

/--
@isnad1 id=lt.1h2v.s4.3165ca788d79 from=translated src=- shape=61bdc3e7 vocab=65c37074
-/
theorem edge_pos (c : ℝ) {x : ℝ} (hx : 0 < x) : 0 < edge c x := by
  rw [edge_of_pos c hx]
  exact Real.exp_pos _

/-- Near zero, the square-inverse exponential is bounded by Mathlib's
already-constructed smooth inverse exponential.
@isnad1 id=le.1h2v.s4.131810045fa0 from=translated src=- shape=5e21409c vocab=285735fd
-/
theorem edge_le_glue {c x : ℝ} (hxc : x ≤ c) :
    edge c x ≤ expNegInvGlue x := by
  by_cases hx : x ≤ 0
  · rw [edge_of_nonpos c hx, expNegInvGlue.zero_of_nonpos hx]
  · have hx' : 0 < x := lt_of_not_ge hx
    rw [edge_of_pos c hx']
    simp only [expNegInvGlue, ite_eq_right hx]
    apply Real.exp_le_exp.mpr
    have hi : x⁻¹ ≤ c / x ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hx')).2
      calc
        x⁻¹ * x ^ 2 = x := by field_simp
        _ ≤ c := hxc
    simpa only [neg_div] using neg_le_neg hi

/-- A family containing the edge and every inverse-power weighted edge.-/
def polynomialEdge (c : ℝ) (p : ℝ[X]) (x : ℝ) : ℝ :=
  p.eval x⁻¹ * edge c x

/--
@isnad1 id=eq.0h2v.s4.b3ad82cdf115 from=translated src=- shape=f2390290 vocab=68b8189f
-/
@[simp] theorem polynomialEdge_zero (c : ℝ) (p : ℝ[X]) :
    polynomialEdge c p 0 = 0 := by simp [polynomialEdge]

/-- Every polynomial in the inverse coordinate is defeated by this actual
edge exponential. The limit is two-sided and includes the zero extension.
@isnad1 id=tendsto.1h2v.s5.f8224c8544c3 from=translated src=- shape=786e0d2f vocab=0d528278
-/
theorem polynomialEdge_tendsto_zero {c : ℝ} (hc : 0 < c) (p : ℝ[X]) :
    Tendsto (polynomialEdge c p) (𝓝 0) (𝓝 0) := by
  apply squeeze_zero_norm'
    (a := fun x : ℝ => ‖p.eval x⁻¹ * expNegInvGlue x‖)
  · filter_upwards [gt_mem_nhds hc] with x hxc
    simp only [polynomialEdge, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (edge_nonneg c x), abs_of_nonneg (expNegInvGlue.nonneg x)]
    exact mul_le_mul_of_nonneg_left (edge_le_glue hxc.le) (abs_nonneg _)
  · simpa only [norm_zero] using (expNegInvGlue.tendsto_polynomial_inv_mul_zero p).norm

/-- The polynomial transformation induced by differentiating an inverse
polynomial times the edge: `2 c X³ p - X² p'`.-/
def derivativePolynomial (c : ℝ) (p : ℝ[X]) : ℝ[X] :=
  C (2 * c) * X ^ 3 * p - X ^ 2 * p.derivative

/--
@isnad1 id=hasderiv.1h3v.s5.5a098175cbab from=translated src=- shape=6a777f2b vocab=c2b96b4d
-/
theorem polynomialEdge_hasDerivAt {c : ℝ} (hc : 0 < c) (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (polynomialEdge c p)
      (polynomialEdge c (derivativePolynomial c p) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [polynomialEdge, edge_of_nonpos c hx.le, mul_zero]
    refine (hasDerivAt_const x 0).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [polynomialEdge, edge_of_nonpos c hy.le]
  · rw [polynomialEdge_zero, hasDerivAt_iff_tendsto_slope]
    refine ((polynomialEdge_tendsto_zero hc (p * X)).mono_left inf_le_left).congr ?_
    intro x
    simp [slope_def_field, polynomialEdge, div_eq_mul_inv, mul_right_comm]
  · have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x :=
      hasDerivAt_inv hx.ne'
    have hpoly := (p.hasDerivAt x⁻¹).comp x hinv
    have hexp := (((hinv.pow 2).const_mul (-c)).exp)
    have hprod := hpoly.mul hexp
    convert! hprod.congr_of_eventuallyEq ?_ using 1
    · simp [polynomialEdge, derivativePolynomial, edge_of_pos c hx, inv_pow,
        div_eq_mul_inv]
      ring
    · filter_upwards [lt_mem_nhds hx] with y hy
      simp [polynomialEdge, edge_of_pos c hy, div_eq_mul_inv, inv_pow]

/--
@isnad1 id=differen.1h2v.s6.7ddd69dcc23d from=translated src=- shape=34f8f121 vocab=de0cb5ed
-/
theorem polynomialEdge_differentiable {c : ℝ} (hc : 0 < c) (p : ℝ[X]) :
    Differentiable ℝ (polynomialEdge c p) :=
  fun x => (polynomialEdge_hasDerivAt hc p x).differentiableAt

/-- The full inverse-polynomial family is smooth, including at the edge.
@isnad1 id=contdiff.1h3v.s5.89a2c53a3111 from=translated src=- shape=fccb42d3 vocab=81d36f13
-/
theorem polynomialEdge_contDiff {c : ℝ} (hc : 0 < c) (p : ℝ[X]) {n : ℕ∞} :
    ContDiff ℝ n (polynomialEdge c p) := by
  apply contDiff_all_iff_nat.2 (fun m => ?_) n
  induction m generalizing p with
  | zero => exact contDiff_zero.2 (polynomialEdge_differentiable hc p).continuous
  | succ m ih =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨polynomialEdge_differentiable hc p, by simp, ?_⟩
    convert! ih (derivativePolynomial c p) using 2
    funext x
    exact (polynomialEdge_hasDerivAt hc p x).deriv

/-- The concrete one-sided exponential edge is `C^∞`.
@isnad1 id=contdiff.1h2v.s5.6aca358f047d from=translated src=- shape=fd390055 vocab=5d56f7e9
-/
theorem edge_contDiff {c : ℝ} (hc : 0 < c) {n : ℕ∞} : ContDiff ℝ n (edge c) := by
  convert! polynomialEdge_contDiff hc (1 : ℝ[X]) (n := n) using 1
  funext x
  simp [polynomialEdge]

/-- The explicit derivative polynomial after `m` differentiations.-/
def jetPolynomial (c : ℝ) (p : ℝ[X]) : ℕ → ℝ[X]
  | 0 => p
  | m + 1 => derivativePolynomial c (jetPolynomial c p m)

/--
@isnad1 id=eq.1h3v.s5.a07bf7d87e4d from=translated src=- shape=a6cbc6b6 vocab=03d13041
-/
theorem iteratedDeriv_polynomialEdge {c : ℝ} (hc : 0 < c) (p : ℝ[X]) (m : ℕ) :
    iteratedDeriv m (polynomialEdge c p) = polynomialEdge c (jetPolynomial c p m) := by
  induction m with
  | zero => simp [jetPolynomial]
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (polynomialEdge_hasDerivAt hc (jetPolynomial c p m) x).deriv

/--
@isnad1 id=eq.0h1v.s4.1c009c5d24e2 from=translated src=- shape=e0d48f24 vocab=2e91eda1
-/
@[simp] theorem polynomialEdge_one (c : ℝ) : polynomialEdge c 1 = edge c := by
  funext x
  simp [polynomialEdge]

/-- Every actual derivative vanishes at the joining point.
@isnad1 id=eq.1h2v.s5.6d2ae246a428 from=translated src=- shape=82e1dfb5 vocab=4e712dc8
-/
theorem iteratedDeriv_edge_zero {c : ℝ} (hc : 0 < c) (m : ℕ) :
    iteratedDeriv m (edge c) 0 = 0 := by
  rw [← polynomialEdge_one c, iteratedDeriv_polynomialEdge hc 1 m]
  exact polynomialEdge_zero c _

/-- Division by an arbitrary natural power stays inside the smooth family.
@isnad1 id=eq.0h3v.s6.ec929ce4471c from=translated src=- shape=c26e6c8c vocab=d00be3fb
-/
theorem polynomialEdge_div_pow (c : ℝ) (p : ℝ[X]) (loss : ℕ) :
    (fun x => polynomialEdge c p x / x ^ loss) = polynomialEdge c (p * X ^ loss) := by
  funext x
  simp [polynomialEdge, div_eq_mul_inv, inv_pow, mul_assoc, mul_comm]

/-- The total quotient, with value zero at the origin, is genuinely smooth.
@isnad1 id=contdiff.1h3v.s6.a84045cde06c from=translated src=- shape=f4a57fd9 vocab=8cee5d0b
-/
theorem edge_div_pow_contDiff {c : ℝ} (hc : 0 < c) (loss : ℕ) {n : ℕ∞} :
    ContDiff ℝ n (fun x => edge c x / x ^ loss) := by
  rw [← polynomialEdge_one c, polynomialEdge_div_pow]
  exact polynomialEdge_contDiff hc _

/-- Every inverse-power weighted derivative of the edge is smooth.
@isnad1 id=contdiff.1h4v.s6.cce7150bad3d from=translated src=- shape=f19e8eb7 vocab=dafad405
-/
theorem weighted_iteratedDeriv_contDiff {c : ℝ} (hc : 0 < c)
    (m loss : ℕ) {n : ℕ∞} :
    ContDiff ℝ n (fun x => iteratedDeriv m (edge c) x / x ^ loss) := by
  rw [← polynomialEdge_one c, iteratedDeriv_polynomialEdge hc 1 m,
    polynomialEdge_div_pow]
  exact polynomialEdge_contDiff hc _

/-- Every derivative decays faster than every inverse power can grow. This
is a limit for the constructed function, with no assumed flatness predicate.
@isnad1 id=tendsto.1h3v.s6.6b1995c97850 from=translated src=- shape=5cb9e1b8 vocab=a493eefa
-/
theorem weighted_iteratedDeriv_tendsto_zero {c : ℝ} (hc : 0 < c) (m loss : ℕ) :
    Tendsto (fun x => iteratedDeriv m (edge c) x / x ^ loss) (𝓝 0) (𝓝 0) := by
  rw [← polynomialEdge_one c, iteratedDeriv_polynomialEdge hc 1 m,
    polynomialEdge_div_pow]
  exact polynomialEdge_tendsto_zero hc _

/-- Exponential flat factors can also be divided when a positive exponential
margin remains. This identity includes the common zero region.
@isnad1 id=eq.0h2v.s5.0f51c8c89a05 from=translated src=- shape=571142e3 vocab=e6df0309
-/
theorem edge_div_edge (c d : ℝ) :
    (fun x => edge c x / edge d x) = edge (c - d) := by
  funext x
  by_cases hx : x ≤ 0
  · simp [edge, hx]
  · simp only [edge, ite_eq_right hx, ← Real.exp_sub]
    congr 1
    ring

/--
@isnad1 id=contdiff.1h3v.s5.19168a4a0c25 from=translated src=- shape=302d7dae vocab=f15f5532
-/
theorem edge_quotient_contDiff {c d : ℝ} (hdc : d < c) {n : ℕ∞} :
    ContDiff ℝ n (fun x => edge c x / edge d x) := by
  rw [edge_div_edge]
  exact edge_contDiff (sub_pos.mpr hdc)

end NavierStokes.FlatCutoff
