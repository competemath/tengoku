import Tengoku.Seed.Analysis.Calculus.Deriv.Comp
import Tengoku.Seed.Analysis.Calculus.Deriv.Prod
import Tengoku.Seed.Analysis.Normed.Group.InfiniteSum
import Tengoku.Seed.Analysis.SpecialFunctions.Integrals.Basic

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Graph restriction and auxiliary averaging

Sections 8.1 and 11 of the candidate manuscript distinguish the pointwise
restriction of an auxiliary lift from its auxiliary average. This file proves
three independent facts:

* uniform pointwise majorants on a lift survive restriction to any graph;
* summable uniform majorants give convergent graph-restricted series;
* even a smooth periodic lift with zero auxiliary average can restrict to the
  constant function one on a prescribed graph.

The first derivative chain rule is also recorded. None of these statements
supplies the manuscript's claimed all-order residual estimates.
-/

noncomputable section

namespace NavierStokes.GraphRestriction

open scoped BigOperators

/-- Evaluate an auxiliary lift on a graph.-/
def pullback {X Y E : Type*} (F : X → Y → E) (γ : X → Y) (x : X) : E :=
  F x (γ x)

section UniformBounds

variable {X Y E : Type*} [NormedAddCommGroup E]

/-- The essential hypothesis is a bound at every auxiliary point.
@isnad1 id=le.1h7v.s5.bfb8cf566d6d from=translated src=- shape=97462be9 vocab=c6055197
-/
theorem pullback_norm_le (F : X → Y → E) (γ : X → Y) (B : X → ℝ)
    (hF : ∀ x y, ‖F x y‖ ≤ B x) (x : X) :
    ‖pullback F γ x‖ ≤ B x :=
  hF x (γ x)

/-- Uniform errors also remain bounded on every graph.
@isnad1 id=le.1h8v.s6.ac1784797e97 from=translated src=- shape=2be4d76a vocab=5627686e
-/
theorem pullback_sub_norm_le (F G : X → Y → E) (γ : X → Y) (B : X → ℝ)
    (hFG : ∀ x y, ‖F x y - G x y‖ ≤ B x) (x : X) :
    ‖pullback F γ x - pullback G γ x‖ ≤ B x :=
  hFG x (γ x)

/--
@isnad1 id=eq.0h8v.s6.e0e5517e6354 from=translated src=- shape=d3c433d4 vocab=ba912cbe
-/
theorem pullback_sum {ι : Type*} (s : Finset ι) (F : ι → X → Y → E)
    (γ : X → Y) (x : X) :
    pullback (fun x y => ∑ i ∈ s, F i x y) γ x =
      ∑ i ∈ s, pullback (F i) γ x := rfl

/-- This is pointwise convergence on the physical graph under a genuinely
uniform, summable bound on the auxiliary lift.
@isnad1 id=summable.2h8v.s6.be3656f37a47 from=translated src=- shape=e8809cc3 vocab=0f566aff
-/
theorem summable_pullback [CompleteSpace E] {ι : Type*}
    (F : ι → X → Y → E) (γ : X → Y) (B : ι → ℝ)
    (hB : Summable B) (hF : ∀ i x y, ‖F i x y‖ ≤ B i) (x : X) :
    Summable (fun i => pullback (F i) γ x) :=
  Summable.of_norm_bounded hB (fun i => hF i x (γ x))

/-- Quantitative control of a graph-restricted sum. The normed group need
not be complete for this bound; completeness in `summable_pullback` supplies
actual convergence.
@isnad1 id=le.2h8v.s6.3858e359c34a from=translated src=- shape=afb6c42e vocab=51f778e7
-/
theorem norm_tsum_pullback_le {ι : Type*}
    (F : ι → X → Y → E) (γ : X → Y) (B : ι → ℝ)
    (hB : Summable B) (hF : ∀ i x y, ‖F i x y‖ ≤ B i) (x : X) :
    ‖∑' i, pullback (F i) γ x‖ ≤ ∑' i, B i :=
  tsum_of_norm_bounded hB.hasSum (fun i => hF i x (γ x))

end UniformBounds

section Derivative

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The graph derivative includes the derivative in the auxiliary direction.
Here `D` is the complete derivative of the lift at the graph point.
@isnad1 id=hasderiv.2h7v.s8.ae73b7e41d76 from=translated src=- shape=1cb82737 vocab=61a9a325
-/
theorem hasDerivAt_pullback (F : ℝ × A → E) (γ : ℝ → A)
    (x : ℝ) (γ' : A) (D : (ℝ × A) →L[ℝ] E)
    (hF : HasFDerivAt F D (x, γ x)) (hγ : HasDerivAt γ γ' x) :
    HasDerivAt (fun t => F (t, γ t)) (D (1, γ')) x := by
  exact hF.comp_hasDerivAt x ((hasDerivAt_id x).prodMk hγ)

/-- A derivative bound must account for the speed of the graph.
@isnad1 id=le.0h4v.s8.8b34e4d5eb2b from=translated src=- shape=4a66a6cc vocab=d4a8372e
-/
theorem graph_derivative_norm_le (D : (ℝ × A) →L[ℝ] E) (γ' : A) :
    ‖D (1, γ')‖ ≤ ‖D‖ * max 1 ‖γ'‖ := by
  simpa only [Prod.norm_def, norm_one] using D.le_opNorm (1, γ')

end Derivative

section ZeroMeanExample

/-- The normalized average on a two-dimensional torus of period `2π`.
Writing it as an iterated integral avoids imposing a quotient presentation.
The example below is periodic in each auxiliary coordinate.-/
def auxiliaryMean (f : (ℝ × ℝ) → ℝ) : ℝ :=
  (∫ z in (0 : ℝ)..(2 * Real.pi),
    ∫ y in (0 : ℝ)..(2 * Real.pi), f (y, z)) / (2 * Real.pi) ^ 2

/-- A lift adapted to an arbitrary prescribed graph.-/
def zeroMeanLift {X : Type*} (γ : X → ℝ × ℝ) (x : X) (y : ℝ × ℝ) : ℝ :=
  Real.cos (y.1 - (γ x).1)

/--
@isnad1 id=eq.0h5v.s5.daeff8374f7a from=translated src=- shape=9deda83b vocab=c13829f8
-/
theorem zeroMeanLift_periodic_first {X : Type*} (γ : X → ℝ × ℝ)
    (x : X) (y z : ℝ) :
    zeroMeanLift γ x (y + 2 * Real.pi, z) = zeroMeanLift γ x (y, z) := by
  unfold zeroMeanLift
  dsimp only
  rw [add_sub_right_comm, Real.cos_add_two_pi]

/--
@isnad1 id=eq.0h5v.s5.a87f6057165c from=translated src=- shape=c0f35a49 vocab=c13829f8
-/
theorem zeroMeanLift_periodic_second {X : Type*} (γ : X → ℝ × ℝ)
    (x : X) (y z : ℝ) :
    zeroMeanLift γ x (y, z + 2 * Real.pi) = zeroMeanLift γ x (y, z) := rfl

/--
@isnad1 id=eq.0h1v.s5.d767ed195a6d from=translated src=- shape=921b52e7 vocab=c95576f8
-/
theorem integral_shifted_cos (a : ℝ) :
    (∫ y in (0 : ℝ)..(2 * Real.pi), Real.cos (y - a)) = 0 := by
  rw [intervalIntegral.integral_comp_sub_right, integral_cos]
  simp only [zero_sub, Real.sin_two_pi_sub, Real.sin_neg, sub_self]

/-- Exact zero auxiliary mean, for every value of the physical variable.
@isnad1 id=eq.0h3v.s4.cdc0be921b0e from=translated src=- shape=b3979b24 vocab=ffcfefbf
-/
theorem auxiliaryMean_zeroMeanLift {X : Type*} (γ : X → ℝ × ℝ) (x : X) :
    auxiliaryMean (zeroMeanLift γ x) = 0 := by
  unfold auxiliaryMean zeroMeanLift
  simp only [integral_shifted_cos, intervalIntegral.integral_zero, zero_div]

/-- Nevertheless, its graph restriction has value one everywhere.
@isnad1 id=eq.0h3v.s4.ad1db6c06fd7 from=translated src=- shape=f0aa36a0 vocab=172887c0
-/
theorem pullback_zeroMeanLift {X : Type*} (γ : X → ℝ × ℝ) (x : X) :
    pullback (zeroMeanLift γ) γ x = 1 := by
  simp only [pullback, zeroMeanLift, sub_self, Real.cos_zero]

/-- The example preserves the prescribed graph's differentiability order,
including smoothness when `n = ∞`.
@isnad1 id=contdiff.1h2v.s7.c5e3851d9ca3 from=translated src=- shape=850312c3 vocab=2f87d5d2
-/
theorem contDiff_zeroMeanLift {n : WithTop ℕ∞} (γ : ℝ → ℝ × ℝ)
    (hγ : ContDiff ℝ n γ) :
    ContDiff ℝ n
      (fun p : ℝ × (ℝ × ℝ) => zeroMeanLift γ p.1 p.2) := by
  unfold zeroMeanLift
  exact Real.contDiff_cos.comp
    ((contDiff_fst.comp contDiff_snd).sub
      ((contDiff_fst.comp hγ).comp contDiff_fst))

/-- For any prescribed graph, auxiliary mean cancellation alone cannot
imply cancellation after graph restriction.
@isnad1 id=not.0h1v.s5.c785a9d07b76 from=translated src=- shape=90735fbe vocab=7644185b
-/
theorem zero_mean_does_not_force_zero (γ : ℝ → ℝ × ℝ) :
    ¬ (∀ F : ℝ → (ℝ × ℝ) → ℝ,
      (∀ x, auxiliaryMean (F x) = 0) → ∀ x, pullback F γ x = 0) := by
  intro h
  have hzero := h (zeroMeanLift γ) (auxiliaryMean_zeroMeanLift γ) 0
  rw [pullback_zeroMeanLift] at hzero
  exact one_ne_zero hzero

end ZeroMeanExample

end NavierStokes.GraphRestriction
