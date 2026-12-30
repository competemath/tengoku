import Tengoku.MerelyTrue.MerelyTrue.Landau.TorusDefs

/-!
set_option linter.style.longLine false

# Torus Integration Lemmas

Box integral machinery, integration by parts on T³, curl integral vanishing,
and the energy method proof that harmonic functions on T³ are constant.
-/
namespace Tengoku.MerelyTrue end Tengoku.MerelyTrue open Tengoku.MerelyTrue
open MeasureTheory Matrix Finset BigOperators Real Filter

noncomputable section

-- ============================================================================
-- Box integral machinery (proved by Aristotle)
-- ============================================================================

section AristotleLemmas
open intervalIntegral

def _root_.Tengoku.MerelyTrue.box3 : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ => Set.Ioc 0 1)

end AristotleLemmas

-- ============================================================================
-- IBP and Stokes axioms
-- ============================================================================

/-- Product rule: ∂(φψ)/∂xᵢ = φ · ∂ψ/∂xᵢ + ψ · ∂φ/∂xᵢ. Proved by Aristotle.
@isnad1 id=eq.2h4v.s8.ae0fdd7719d9 from=translated src=- shape=81bef2e9 vocab=cff85675
-/
lemma _root_.Tengoku.MerelyTrue.torusGradX_mul (φ ψ : Torus3 → ℝ) (i : Fin 3)
    (hφ : Differentiable ℝ (periodicLift φ))
    (hψ : Differentiable ℝ (periodicLift ψ)) :
    ∀ x : Torus3, torusGradX (fun z => φ z * ψ z) x i =
      φ x * torusGradX ψ x i + ψ x * torusGradX φ x i := by
  intro x
  simp only [torusGradX]
  have hlift : periodicLift (fun z => φ z * ψ z) = periodicLift φ * periodicLift ψ := by
    ext y; simp [periodicLift, Pi.mul_apply]
  rw [hlift]
  let x₀ := (torusMk_surjective x).choose
  have hx₀ := (torusMk_surjective x).choose_spec
  rw [fderiv_mul hφ.differentiableAt hψ.differentiableAt]
  simp only [_root_.add_apply, periodicLift, Function.comp_apply]
  rw [show torusMk x₀ = x from hx₀]
  simp [smul_eq_mul]

end
-- Tengoku: root names of this library moved to Tengoku.MerelyTrue so they do not collide with other libraries (generated)
