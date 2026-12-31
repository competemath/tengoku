import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.Definitions
import Tengoku

namespace OAI

/-!
# The added variable is a genuine polynomial indeterminate

The target encodes `R[w]` as a polynomial algebra on five independent
variables. Here that encoding is identified with the literal univariate
polynomial ring over `R 4`, fixing all original variables. Conjugating
algebra automorphisms through this equivalence shows that the target's
stabilization criterion is exactly the one in the source, with no
condition that the automorphism preserve the coefficient subring.
-/

namespace StableCoordinate

open MvPolynomial

/-- The last of five independent variables becomes the new indeterminate;
the first four become coefficient variables.-/
noncomputable def stabilizationEquiv : R 5 ≃ₐ[ℂ] Polynomial (R 4) :=
  (renameEquiv ℂ (finSuccEquivLast : Fin 5 ≃ Option (Fin 4))).trans
    (optionEquivLeft ℂ (Fin 4))

/--
@isnad1 id=eq.0h1v.s10.a83277ba945d from=translated src=- shape=f9a8afce vocab=ec8d72cf
-/
@[simp]
theorem stabilizationEquiv_X_castSucc (i : Fin 4) :
    stabilizationEquiv (X i.castSucc) = Polynomial.C (X i) := by
  simp [stabilizationEquiv, renameEquiv_apply]

/--
@isnad1 id=eq.0h0v.s9.30e29f4340ed from=translated src=- shape=d50aea1c vocab=34976691
-/
@[simp]
theorem stabilizationEquiv_X_last :
    stabilizationEquiv (X 4) = Polynomial.X := by
  have h : (finSuccEquivLast : Fin 5 ≃ Option (Fin 4)) (4 : Fin 5) = none :=
    finSuccEquivLast_last
  simp [stabilizationEquiv, renameEquiv_apply, h]

/--
@isnad1 id=eq.0h1v.s10.007fc526df0e from=translated src=- shape=3674e181 vocab=45f4afb5
-/
@[simp]
theorem stabilizationEquiv_stabilize (g : R 4) :
    stabilizationEquiv (stabilize g) = Polynomial.C g := by
  have h : stabilizationEquiv.toAlgHom.comp stabilize =
      (Polynomial.CAlgHom : R 4 →ₐ[ℂ] Polynomial (R 4)) := by
    ext i
    simp [stabilize]
  exact AlgHom.congr_fun h g

/--
@isnad1 id=eq.0h1v.s10.2f063ba9bd6c from=translated src=- shape=6bc9c32d vocab=589bc09e
-/
@[simp]
theorem stabilizationEquiv_symm_C (g : R 4) :
    stabilizationEquiv.symm (Polynomial.C g) = stabilize g := by
  apply stabilizationEquiv.injective
  simp

/-- Adjoining the variable does not identify distinct original polynomials.
@isnad1 id=injectiv.0h0v.s8.38b51af229bc from=translated src=- shape=088faf87 vocab=b3d370fa
-/
theorem stabilize_injective : Function.Injective stabilize := by
  intro g h hgh
  apply Polynomial.C_injective
  simpa using congrArg stabilizationEquiv hgh

/-- The added variable is not already in the original four-variable subring.
@isnad1 id=not.0h0v.s8.d4e1785623dc from=translated src=- shape=629e6d6d vocab=9305d7cf
-/
theorem last_variable_not_mem_stabilize_range :
    (X 4 : R 5) ∉ Set.range stabilize := by
  rintro ⟨g, hg⟩
  have h := congrArg stabilizationEquiv hg
  simp only [stabilizationEquiv_stabilize, stabilizationEquiv_X_last] at h
  exact Polynomial.X_ne_C g h.symm

end StableCoordinate

end OAI
