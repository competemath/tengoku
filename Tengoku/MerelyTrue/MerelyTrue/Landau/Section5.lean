import Tengoku.MerelyTrue.MerelyTrue.Landau.Defs
import Tengoku.MerelyTrue.MerelyTrue.Landau.Section3

/-!
set_option linter.style.longLine false

# Polynomial Matching (Section 5)

Temperature is spatially constant, Lorentz force expansion, and polynomial
identity matching that constrains the Maxwellian parameters (a, b, c) from the
Vlasov transport equation.
-/

open Matrix Finset BigOperators Real MeasureTheory
noncomputable section
namespace VML

-- ============================================================================
-- Helper lemma proved by Aristotle
-- ============================================================================

/-- Expansion of (E + v×B)·(b + 2cv) = E·b + v·(2cE + B×b).
    Uses (v×B)·v = 0 and (v×B)·b = v·(B×b).
    Proved by Aristotle (Harmonic).-/
lemma lorentz_force_expansion (E b B v : Fin 3 → ℝ) (c : ℝ) :
    dotProduct (E + cross v B) (b + (2 * c) • v) =
    dotProduct E b + dotProduct v ((2 * c) • E + cross B b) := by
  unfold cross dotProduct
  simp [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

-- ============================================================================
-- Section 5c: Polynomial Matching (Section 5 of tex)
-- Reference: Lemmas 13-17
-- ============================================================================

/-- Lemma 14 (Temperature is spatially constant).
    Reference: lem:T_constant

    Under the conditions of Lemma 13, ∇ₓc = 0, i.e., T(x) ≡ T∞ is a
    global constant.

    Proof: The O(|v|³) terms give (v · ∇c)|v|² = 0 for all v.
    Choosing v = t eᵢ for t → ∞ shows ∂ₓᵢ c = 0 for each i.
    Since c = -1/(2T), T is constant.-/
theorem temperature_constant
    (X : Type*)
    (c : X → ℝ)
    (gradX : (X → ℝ) → X → (Fin 3 → ℝ))
    (hcubic : ∀ x v, dotProduct v (gradX c x) * normSq v = 0) :
    ∀ x, gradX c x = 0 := by
  intro x; exact cubic_coeff_zero (gradX c x) (fun v => hcubic x v)

end VML
