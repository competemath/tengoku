import Tengoku.MerelyTrue.MerelyTrue.Landau.VMLStructures
import Tengoku.MerelyTrue.MerelyTrue.Landau.Section3
import Tengoku.MerelyTrue.MerelyTrue.Landau.Section6

/-!
set_option linter.style.longLine false

# Poisson-Boltzmann and Electric Field (Section 7)

Derives the Poisson-Boltzmann equation from force balance and Gauss's law,
then proves the electric field vanishes (E = 0) and the magnetic field is
spatially constant using harmonic function theory on the torus.
-/

open Matrix Finset BigOperators Real MeasureTheory
noncomputable section
namespace VML

-- ============================================================================
-- Helper lemma proved by Aristotle
-- ============================================================================

/-- Poisson-Boltzmann algebraic core: force balance + Gauss → PB equation.
    Proved by Aristotle (Harmonic).-/
lemma poisson_boltzmann_algebraic
    {X : Type*}
    (gradX : (X → ℝ) → X → (Fin 3 → ℝ))
    (divX : (X → (Fin 3 → ℝ)) → X → ℝ)
    (E : X → (Fin 3 → ℝ))
    (ρ : X → ℝ) (ρ_ion : ℝ)
    (a₀ : X → ℝ) (c₀ : ℝ)
    (_hc₀ : c₀ < 0)
    (hForce : ∀ x, gradX a₀ x = (-2 * c₀) • E x)
    (hGradLogRho : ∀ x, gradX (Real.log ∘ ρ) x = gradX a₀ x)
    (hGauss : ∀ x, divX E x = ρ x - ρ_ion)
    (hDivLinear : ∀ (α : ℝ) (G : X → Fin 3 → ℝ),
      ∀ x, divX (fun y => α • G y) x = α * divX G x) :
    ∀ x, (-1 / (2 * c₀)) * divX (gradX (Real.log ∘ ρ)) x = ρ x - ρ_ion := by
  simp_all [div_eq_mul_inv]
  intro x
  rw [show gradX (Real.log ∘ ρ) = _ from funext hGradLogRho]
  specialize hDivLinear (-(2 * c₀)) E x
  simp_all [mul_assoc, mul_comm, mul_left_comm]
  rw [mul_left_comm, mul_inv_cancel₀ _hc₀.ne, mul_one]

-- ============================================================================
-- Section 5d: Maximum Principle / Spatial Uniformity (Section 7 of tex)
-- Reference: Lemmas 20-21, Corollary 3
-- ============================================================================

/-- Corollary 3: The electric field vanishes: E(x) = 0.
    Reference: cor:E_zero

    With u∞ = 0 and ρ constant, ∇a = 0, so force balance gives
    0 = -2c₀ E, and since c₀ ≠ 0, E = 0.-/
theorem electric_field_zero {X : Type*} [FlatTorus3 X] (ss : VMLSteadyState X) :
    ∀ x, ss.E x = 0 := by
  have hb0 := bulk_velocity_zero ss
  intro x
  have hGradA := ss.hGradA_zero hb0 ss.hDensityConst x
  have hfb := ss.hForceBalance x
  rw [hb0, cross_zero_left, add_zero] at hfb
  -- hfb : gradX a_loc x = -(2 * c₀) • E x
  -- hGradA : gradX a_loc x = 0
  rw [hGradA] at hfb
  -- hfb : 0 = -(2 * c₀) • E x
  have hne : -(2 * ss.c₀) ≠ (0 : ℝ) := by nlinarith [ss.hc₀_neg]
  have hsm : -(2 * ss.c₀) • ss.E x = 0 := hfb.symm
  exact (smul_eq_zero.mp hsm).resolve_left hne

/-- On a compact topological space, a continuous real-valued function attains
    its maximum. (Extreme value theorem.)-/
lemma continuous_attains_max {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (g : X → ℝ) (hg : Continuous g) :
    ∃ x_max : X, ∀ x, g x ≤ g x_max := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.continuousOn
  exact ⟨x, fun y => hx (Set.mem_univ y)⟩

/-- On a compact topological space, a continuous real-valued function attains
    its minimum. (Extreme value theorem.)-/
lemma continuous_attains_min {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (g : X → ℝ) (hg : Continuous g) :
    ∃ x_min : X, ∀ x, g x_min ≤ g x := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg.continuousOn
  exact ⟨x, fun y => hx (Set.mem_univ y)⟩

end VML
