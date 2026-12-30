import Tengoku.Seed.Analysis.SpecialFunctions.Pow.Real
import Tengoku.Seed.Tactic.FieldSimp
import Tengoku.Seed.Tactic.Linarith
import Tengoku.Seed.Tactic.Ring

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Algebra of the manuscript coordinates

This module checks the algebra in equations (3)--(5). It does not construct a
smooth inverse coordinate chart, a Navier--Stokes solution, or a singularity.
`q ^ b` below denotes the real power, while `η ^ 2` is a natural power.
-/

namespace NavierStokes.CoordinateAlgebra

noncomputable section

def A (h : ℝ) : ℝ := 1 / 2 + h
def D (h : ℝ) : ℝ := 1 / 2 - h
def d (η : ℝ) : ℝ := 1 - η ^ 2
def L (h η : ℝ) : ℝ := 1 - 2 * h * η ^ 2

/--
@isnad1 id=eq.0h1v.s4.4ce61ed2a325 from=translated src=- shape=72c058d5 vocab=ec9db374
-/
theorem A_add_D (h : ℝ) : A h + D h = 1 := by
  unfold A D
  ring

/--
@isnad1 id=eq.0h2v.s5.c5f03866ab6f from=translated src=- shape=c529c114 vocab=f4118983
-/
theorem L_sub_two_D (h η : ℝ) : L h η - 2 * D h * η ^ 2 = d η := by
  unfold L D d
  ring

/--
@isnad1 id=eq.0h2v.s5.e77b0f123b4c from=translated src=- shape=32b7d32b vocab=2c8be88e
-/
theorem d_add_two_D (h η : ℝ) : d η + 2 * D h * η ^ 2 = L h η := by
  unfold L D d
  ring

/-- Eliminating `η` from `z = q^D η` gives the implicit formula for `τ`.
@isnad1 id=eq.1h3v.s6.ce40af9a130e from=translated src=- shape=796fc6d1 vocab=4583432c
-/
theorem forward_coordinate_identity {q : ℝ} (hq : 0 < q) (h η : ℝ) :
    q * d η = q - (q ^ D h * η) ^ 2 * q ^ (2 * h) := by
  have hp : (q ^ D h) ^ 2 * q ^ (2 * h) = q := by
    rw [← Real.rpow_mul_natCast hq.le, ← Real.rpow_add hq]
    have he : D h * (2 : ℕ) + 2 * h = (1 : ℝ) := by unfold D; ring
    rw [he, Real.rpow_one]
  calc
    q * d η = q - q * η ^ 2 := by unfold d; ring
    _ = q - ((q ^ D h) ^ 2 * q ^ (2 * h)) * η ^ 2 := by rw [hp]
    _ = _ := by ring

/--
@isnad1 id=lt.1h1v.s5.1067bd243cbe from=translated src=- shape=819184a5 vocab=d82ca94c
-/
theorem D_pos {h : ℝ} (hh : h < 1 / 2) : 0 < D h := by
  unfold D
  linarith

/--
@isnad1 id=lt.1h1v.s5.773db77b0354 from=translated src=- shape=7435647d vocab=99f7f226
-/
theorem d_pos {η : ℝ} (hη : η ^ 2 < 1) : 0 < d η := by
  unfold d
  linarith

/-- The explicit smallness condition needed for the manuscript's `L > 0`.
@isnad1 id=lt.3h2v.s6.96cc2944b051 from=translated src=- shape=a705d004 vocab=5aa22fb2
-/
theorem L_pos {h η : ℝ} (hh₀ : 0 ≤ h) (hh : h < 1 / 2)
    (hη : η ^ 2 ≤ 1) : 0 < L h η := by
  unfold L
  nlinarith [mul_nonneg hh₀ (sub_nonneg.mpr hη)]

/-- Determinant of the forward coordinate Jacobian for
`τ = q (1-η²)` and `z = q^D η`. The derivative of `q^D` is
written as `D * (q^D/q)` on the positive half-line.
@isnad1 id=eq.1h3v.s7.25575c4581de from=translated src=- shape=c8936da8 vocab=f86abee4
-/
theorem jacobian_det {q : ℝ} (hq : q ≠ 0) (h η : ℝ) :
    d η * q ^ D h - (-2 * q * η) * (D h * η * (q ^ D h / q)) =
      q ^ D h * L h η := by
  field_simp
  unfold d D L
  ring

/--
@isnad1 id=lt.4h3v.s7.451dbe02d3bb from=translated src=- shape=3655703b vocab=ee9b1e08
-/
theorem jacobian_det_pos {q h η : ℝ} (hq : 0 < q)
    (hh₀ : 0 ≤ h) (hh : h < 1 / 2) (hη : η ^ 2 ≤ 1) :
    0 < d η * q ^ D h - (-2 * q * η) * (D h * η * (q ^ D h / q)) := by
  rw [jacobian_det hq.ne']
  exact mul_pos (Real.rpow_pos_of_pos hq _) (L_pos hh₀ hh hη)

/-- The inverse Jacobian acting on `(τ',z')`, first component.-/
def inverseQ (q h η τ' z' : ℝ) : ℝ :=
  (τ' + 2 * q * η * z' / q ^ D h) / L h η

/-- The inverse Jacobian acting on `(τ',z')`, second component.-/
def inverseEta (q h η τ' z' : ℝ) : ℝ :=
  (d η * z' / q ^ D h - D h * η * τ' / q) / L h η

/--
@isnad1 id=eq.2h5v.s6.a71770e075c4 from=translated src=- shape=fbac8e74 vocab=34e4e493
-/
theorem inverse_satisfies_tau {q h η : ℝ} (hq : 0 < q)
    (hL : L h η ≠ 0) (τ' z' : ℝ) :
    d η * inverseQ q h η τ' z' -
        2 * q * η * inverseEta q h η τ' z' = τ' := by
  have hpow : q ^ D h ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  unfold inverseQ inverseEta
  field_simp [hq.ne', hpow, hL]
  unfold d D L
  ring

/--
@isnad1 id=eq.2h5v.s6.71f555c114d5 from=translated src=- shape=3ed376c6 vocab=e681b603
-/
theorem inverse_satisfies_z {q h η : ℝ} (hq : 0 < q)
    (hL : L h η ≠ 0) (τ' z' : ℝ) :
    D h * η * (q ^ D h / q) * inverseQ q h η τ' z' +
        q ^ D h * inverseEta q h η τ' z' = z' := by
  have hpow : q ^ D h ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  unfold inverseQ inverseEta
  field_simp [hq.ne', hpow, hL]
  unfold d D L
  ring

/--
@isnad1 id=eq.2h5v.s7.5262b58b6957 from=translated src=- shape=4d0f5a64 vocab=b255f90b
-/
theorem inverseQ_recover {q h η : ℝ} (hq : 0 < q) (hL : L h η ≠ 0)
    (q' η' : ℝ) :
    inverseQ q h η (d η * q' - 2 * q * η * η')
      (D h * η * (q ^ D h / q) * q' + q ^ D h * η') = q' := by
  have hpow : q ^ D h ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  unfold inverseQ
  field_simp
  unfold d D L
  ring

/--
@isnad1 id=eq.2h5v.s7.c1bc393a043d from=translated src=- shape=d99a10d4 vocab=a1f7871b
-/
theorem inverseEta_recover {q h η : ℝ} (hq : 0 < q) (hL : L h η ≠ 0)
    (q' η' : ℝ) :
    inverseEta q h η (d η * q' - 2 * q * η * η')
      (D h * η * (q ^ D h / q) * q' + q ^ D h * η') = η' := by
  have hpow : q ^ D h ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  unfold inverseEta
  field_simp
  unfold d D L
  ring

/-- Uniqueness of the coordinate rates from the two forward differential
relations. This is a pointwise algebraic claim, with no inverse-function
existence assumption hidden in its statement.
@isnad1 id=and.4h7v.s7.ee075c055729 from=translated src=- shape=73e79717 vocab=89423e12
-/
theorem rates_unique {q h η q' η' τ' z' : ℝ} (hq : 0 < q)
    (hL : L h η ≠ 0) (hτ : d η * q' - 2 * q * η * η' = τ')
    (hz : D h * η * (q ^ D h / q) * q' + q ^ D h * η' = z') :
    q' = inverseQ q h η τ' z' ∧ η' = inverseEta q h η τ' z' := by
  constructor
  · rw [← hτ, ← hz]
    exact (inverseQ_recover hq hL q' η').symm
  · rw [← hτ, ← hz]
    exact (inverseEta_recover hq hL q' η').symm

def qTime (h η : ℝ) : ℝ := -1 / L h η
def etaTime (q h η : ℝ) : ℝ := D h * η / (q * L h η)
def xTime (q h η X : ℝ) : ℝ := X / (q * L h η)
def qAxial (q h η : ℝ) : ℝ := 2 * η * q / (q ^ D h * L h η)
def etaAxial (q h η : ℝ) : ℝ := d η / (q ^ D h * L h η)
def xAxial (q h η X : ℝ) : ℝ := -2 * η * X / (q ^ D h * L h η)

/--
@isnad1 id=and.0h3v.s5.294cd5614191 from=translated src=- shape=4e42e115 vocab=8658374d
-/
theorem time_rates (q h η : ℝ) :
    inverseQ q h η (-1) 0 = qTime h η ∧
      inverseEta q h η (-1) 0 = etaTime q h η := by
  constructor
  · simp [inverseQ, qTime]
  · unfold inverseEta etaTime
    simp
    ring

/--
@isnad1 id=and.0h3v.s5.de613cfe0c85 from=translated src=- shape=60cae784 vocab=27f64ab2
-/
theorem axial_rates (q h η : ℝ) :
    inverseQ q h η 0 1 = qAxial q h η ∧
      inverseEta q h η 0 1 = etaAxial q h η := by
  constructor <;> simp only [inverseQ, inverseEta, qAxial, etaAxial] <;> ring

/--
@isnad1 id=eq.1h3v.s6.c810d2d3fd98 from=translated src=- shape=18f3ea9e vocab=6c528114
-/
theorem qAxial_rpow {q : ℝ} (hq : 0 < q) (h η : ℝ) :
    qAxial q h η = 2 * η * q ^ (1 - D h) / L h η := by
  rw [Real.rpow_sub hq, Real.rpow_one]
  unfold qAxial
  ring

/--
@isnad1 id=eq.0h4v.s5.93510d53da8e from=translated src=- shape=914f84d8 vocab=5d41cf18
-/
theorem xTime_from_qTime (q h η X : ℝ) :
    xTime q h η X = -(X / q) * qTime h η := by
  unfold xTime qTime
  ring

/--
@isnad1 id=eq.1h4v.s5.fb83ed2074be from=translated src=- shape=427d9da4 vocab=598f8fd4
-/
theorem xAxial_from_qAxial {q : ℝ} (hq : q ≠ 0) (h η X : ℝ) :
    xAxial q h η X = -(X / q) * qAxial q h η := by
  by_cases hL : L h η = 0
  · simp [xAxial, qAxial, hL]
  by_cases hp : q ^ D h = 0
  · simp [xAxial, qAxial, hp]
  unfold xAxial qAxial
  field_simp [hq, hL, hp]

/-- The `T_b` coefficient in equation (4), at a profile jet `(F,FX,Fη)`.-/
def timeCoeff (b h η X F FX Fη : ℝ) : ℝ :=
  (-b * F + D h * η * Fη + X * FX) / L h η

/-- The `Z_b` coefficient in equation (4), at a profile jet `(F,FX,Fη)`.-/
def axialCoeff (b h η X F FX Fη : ℝ) : ℝ :=
  (2 * η * b * F + d η * Fη - 2 * η * X * FX) / L h η

/-- Product/chain-rule expression for the time derivative of `q^b F(X,η)`.
The theorem checks its exact coefficient and power of `q`; analytic
derivative hypotheses are separate from this algebraic identity.
@isnad1 id=eq.1h8v.s7.c1ca94d265b5 from=translated src=- shape=1ee9c4ad vocab=626bee45
-/
theorem time_chain_coefficient {q : ℝ} (hq : 0 < q)
    (b h η X F FX Fη : ℝ) :
    b * q ^ (b - 1) * qTime h η * F +
        q ^ b * (FX * xTime q h η X + Fη * etaTime q h η) =
      q ^ (b - 1) * timeCoeff b h η X F FX Fη := by
  rw [Real.rpow_sub_one hq.ne']
  unfold qTime xTime etaTime timeCoeff
  ring

/-- Product/chain-rule expression for the axial derivative of `q^b F(X,η)`.
@isnad1 id=eq.1h8v.s7.0a985ff71acd from=translated src=- shape=19c0c288 vocab=dab80f7f
-/
theorem axial_chain_coefficient {q : ℝ} (hq : 0 < q)
    (b h η X F FX Fη : ℝ) :
    b * q ^ (b - 1) * qAxial q h η * F +
        q ^ b * (FX * xAxial q h η X + Fη * etaAxial q h η) =
      q ^ (b - D h) * axialCoeff b h η X F FX Fη := by
  by_cases hL : L h η = 0
  · simp [qAxial, xAxial, etaAxial, axialCoeff, hL]
  have hpow : q ^ D h ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  rw [Real.rpow_sub_one hq.ne', Real.rpow_sub hq]
  unfold qAxial xAxial etaAxial axialCoeff
  field_simp [hq.ne', hpow, hL]; ring

/-- Algebra behind the incompressibility formula (5). The two hypotheses
are the primitive identities `(X Ubar)_X = U` and its `η` derivative.
@isnad1 id=eq.2h10v.s8.1315b560f713 from=translated src=- shape=13194438 vocab=33306b78
-/
theorem incompressibility_numerator
    (h η X U UX Uη Ubar UbarX Ubarη UbarηX : ℝ)
    (hU : Ubar + X * UbarX = U) (hUη : Ubarη + X * UbarηX = Uη) :
    2 * η * U - 2 * D h * η * Ubar - d η * Ubarη +
        X * (2 * η * UX - 2 * D h * η * UbarX - d η * UbarηX) =
      2 * A h * η * U - d η * Uη + 2 * η * X * UX := by
  calc
    _ = 2 * η * U - 2 * D h * η * (Ubar + X * UbarX) -
        d η * (Ubarη + X * UbarηX) + 2 * η * X * UX := by ring
    _ = _ := by rw [hU, hUη]; unfold A D; ring

/--
@isnad1 id=eq.2h10v.s8.f80a60be129d from=translated src=- shape=a61eaaf4 vocab=88c6aa40
-/
theorem incompressibility_coefficient
    (h η X U UX Uη Ubar UbarX Ubarη UbarηX : ℝ)
    (hU : Ubar + X * UbarX = U) (hUη : Ubarη + X * UbarηX = Uη) :
    (2 * η * U - 2 * D h * η * Ubar - d η * Ubarη +
        X * (2 * η * UX - 2 * D h * η * UbarX - d η * UbarηX)) / L h η =
      -axialCoeff (-A h) h η X U UX Uη := by
  rw [incompressibility_numerator h η X U UX Uη Ubar UbarX Ubarη UbarηX hU hUη]
  unfold axialCoeff
  ring

end

end NavierStokes.CoordinateAlgebra
