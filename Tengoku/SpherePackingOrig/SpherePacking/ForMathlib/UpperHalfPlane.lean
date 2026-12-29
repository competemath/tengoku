module

public import Tengoku

/-!
# The Upper Half-Plane

Auxiliary lemmas about the upper half-plane.
-/

@[expose] public section

-- Probably put it at LinearAlgebra/Matrix/SpecialLinearGroup.lean

/--
@isnad1 id=eq.0h0v.s7.815fc50b5d53 from=translated src=- shape=a53186dd vocab=af08e0cc
-/
theorem ModularGroup.modular_S_sq : S * S = -1 := by
  ext i j
  simp [S]
  fin_cases i <;> fin_cases j <;> simp
