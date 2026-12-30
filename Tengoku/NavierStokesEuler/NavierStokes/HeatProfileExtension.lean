import Tengoku.NavierStokesEuler.NavierStokes.RadialHeatProfile
import Tengoku.NavierStokesEuler.NavierStokes.BorelExtension
import Tengoku.NavierStokesEuler.NavierStokes.EndpointExtension

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# A genuine smooth extension of the radial heat profile

For each fixed `a > 1`, the actual gamma-integral derivative kernels prescribe
all right jets at zero. A constructed Taylor--Borel series realizes precisely
these jets on the negative side. Gluing the two branches preserves the actual
heat profile on the entire nonnegative half-line and gives a globally smooth
function. No kernel formula at a negative argument is used.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.HeatProfileExtension

open RadialHeatProfile

/-- The actual right endpoint jets, as derived from the integral kernels.-/
noncomputable def endpointJet (a : ℝ) (n : ℕ) : ℝ := profileJet a n 0

theorem endpointJet_eq_gamma {a : ℝ} (ha : 1 < a) (n : ℕ) :
    endpointJet a n =
      (Real.Gamma a)⁻¹ * derivativeCoeff a n * Real.Gamma (a + (n : ℝ)) := by
  rw [endpointJet, profileJet, moment_zero ha]

theorem profileJet_continuousOn {a : ℝ} (ha : 1 < a) (n : ℕ) :
    ContinuousOn (profileJet a n) (Ici 0) :=
  continuousOn_const.mul (moment_continuousOn ha n)

/-- The negative branch is the actual compactly supported Borel series.-/
noncomputable def leftBranch (a : ℝ) : ℝ → ℝ := BorelExtension.extension (endpointJet a)

theorem leftBranch_contDiff (a : ℝ) : ContDiff ℝ ∞ (leftBranch a) :=
  BorelExtension.extension_contDiff (endpointJet a)

theorem leftBranch_jets (a : ℝ) (n : ℕ) :
    iteratedDeriv n (leftBranch a) 0 = endpointJet a n :=
  BorelExtension.extension_jets (endpointJet a) n

theorem leftBranch_left_jets (a : ℝ) (n : ℕ) :
    iteratedDerivWithin n (leftBranch a) (Iic 0) 0 = endpointJet a n := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Iic 0)
      ((leftBranch_contDiff a).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).contDiffAt (mem_Iic.mpr le_rfl)]
  exact leftBranch_jets a n

theorem leftBranch_zero (a : ℝ) : leftBranch a 0 = profile a 0 := by
  have h := leftBranch_jets a 0
  simpa only [iteratedDeriv_zero, endpointJet, profileJet, derivativeCoeff,
    mul_one, profile] using h

/-- The globally defined extension. The original profile is used at every
positive argument, and matching zeroth jets preserve it at zero as well.-/
noncomputable def extension (a : ℝ) : ℝ → ℝ :=
  EndpointExtension.glue 0 (leftBranch a) (profile a)

theorem extension_eq_profile (a : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    extension a z = profile a z :=
  EndpointExtension.glue_eqOn_right (leftBranch_zero a) hz

theorem extension_eq_leftBranch (a : ℝ) {z : ℝ} (hz : z ≤ 0) :
    extension a z = leftBranch a z := EndpointExtension.glue_eq_left hz

theorem extension_zero {a : ℝ} (ha : 1 < a) : extension a 0 = 1 := by
  rw [extension_eq_profile a le_rfl, profile_zero ha]

theorem extension_pos {a z : ℝ} (ha : 1 < a) (hz : 0 ≤ z) :
    0 < extension a z := by
  rw [extension_eq_profile a hz]
  exact profile_pos ha hz

theorem extension_zero_of_le_neg_one (a : ℝ) {z : ℝ} (hz : z ≤ -1) :
    extension a z = 0 := by
  rw [extension_eq_leftBranch a (by linarith)]
  exact BorelExtension.extension_zero_of_one_le_abs (endpointJet a)
    ((by linarith : (1 : ℝ) ≤ -z).trans (neg_le_abs z))

/-! ## Global fixed-order derivative bounds -/

/-- The convergent majorant from the actual Borel construction.-/
noncomputable def leftBound (a : ℝ) (n : ℕ) : ℝ :=
  ∑' j : ℕ, BorelExtension.majorant (endpointJet a) n j

theorem leftBranch_derivative_bound (a : ℝ) (n : ℕ) (z : ℝ) :
    ‖iteratedDeriv n (leftBranch a) z‖ ≤ leftBound a n := by
  rw [leftBranch, BorelExtension.iteratedDeriv_extension]
  exact tsum_of_norm_bounded (BorelExtension.majorant_summable (endpointJet a) n).hasSum
    (fun j => BorelExtension.norm_iteratedDeriv_term_le_majorant (endpointJet a) n j z)

theorem leftBound_nonneg (a : ℝ) (n : ℕ) : 0 ≤ leftBound a n :=
  (norm_nonneg _).trans (leftBranch_derivative_bound a n 0)

/-- A finite bound at every fixed order, uniform over the entire real line.-/
noncomputable def derivativeBound (a : ℝ) (n : ℕ) : ℝ :=
  max (leftBound a n)
    (|(Real.Gamma a)⁻¹ * derivativeCoeff a n| * Real.Gamma (a + (n : ℝ)))

theorem derivativeBound_nonneg (a : ℝ) (n : ℕ) : 0 ≤ derivativeBound a n :=
  (leftBound_nonneg a n).trans (le_max_left _ _)

/-! ## Physical parameter composition -/

/-- Diffusion-parametrized profile; negative diffusion uses only the Borel
extension, never the original gamma-integral expression.-/
noncomputable def scaledProfile (a X ν : ℝ) : ℝ := extension a (2 * ν / X)

theorem scaledProfile_eq_profile (a : ℝ) {X ν : ℝ} (hX : 0 < X) (hν : 0 ≤ ν) :
    scaledProfile a X ν = profile a (2 * ν / X) :=
  extension_eq_profile a (by positivity)

noncomputable def physicalProfile (a X η : ℝ) : ℝ := scaledProfile a X (1 - η ^ 2)

theorem physicalProfile_eq_profile (a : ℝ) {X η : ℝ} (hX : 0 < X)
    (hη : η ∈ Icc (-1 : ℝ) 1) :
    physicalProfile a X η = profile a (2 * (1 - η ^ 2) / X) := by
  apply scaledProfile_eq_profile a hX
  have hp : 0 ≤ (η + 1) * (1 - η) := mul_nonneg (by linarith [hη.1]) (by linarith [hη.2])
  nlinarith

end NavierStokes.HeatProfileExtension
