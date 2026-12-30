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

/--
@isnad1 id=eq.1h2v.s5.8098b099735e from=translated src=- shape=c60b4c54 vocab=cb0d06be
-/
theorem endpointJet_eq_gamma {a : ℝ} (ha : 1 < a) (n : ℕ) :
    endpointJet a n =
      (Real.Gamma a)⁻¹ * derivativeCoeff a n * Real.Gamma (a + (n : ℝ)) := by
  rw [endpointJet, profileJet, moment_zero ha]

/--
@isnad1 id=continuo.1h2v.s5.00cdd61151d3 from=translated src=- shape=ffb02290 vocab=cf78e7b6
-/
theorem profileJet_continuousOn {a : ℝ} (ha : 1 < a) (n : ℕ) :
    ContinuousOn (profileJet a n) (Ici 0) :=
  continuousOn_const.mul (moment_continuousOn ha n)

/-- The negative branch is the actual compactly supported Borel series.-/
noncomputable def leftBranch (a : ℝ) : ℝ → ℝ := BorelExtension.extension (endpointJet a)

/--
@isnad1 id=contdiff.0h1v.s5.6fd8a9e001d5 from=translated src=- shape=0fc4d29f vocab=f37be34c
-/
theorem leftBranch_contDiff (a : ℝ) : ContDiff ℝ ∞ (leftBranch a) :=
  BorelExtension.extension_contDiff (endpointJet a)

/--
@isnad1 id=eq.0h2v.s5.2522c31a4d11 from=translated src=- shape=68962553 vocab=2b2a422b
-/
theorem leftBranch_jets (a : ℝ) (n : ℕ) :
    iteratedDeriv n (leftBranch a) 0 = endpointJet a n :=
  BorelExtension.extension_jets (endpointJet a) n

/--
@isnad1 id=eq.0h2v.s5.886b74711c2d from=translated src=- shape=fd108c61 vocab=f7449d3f
-/
theorem leftBranch_left_jets (a : ℝ) (n : ℕ) :
    iteratedDerivWithin n (leftBranch a) (Iic 0) 0 = endpointJet a n := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Iic 0)
      ((leftBranch_contDiff a).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).contDiffAt (mem_Iic.mpr le_rfl)]
  exact leftBranch_jets a n

/--
@isnad1 id=eq.0h1v.s4.c82ca5997763 from=translated src=- shape=0b6ad2e9 vocab=f2c8f1fd
-/
theorem leftBranch_zero (a : ℝ) : leftBranch a 0 = profile a 0 := by
  have h := leftBranch_jets a 0
  simpa only [iteratedDeriv_zero, endpointJet, profileJet, derivativeCoeff,
    mul_one, profile] using h

/-- The globally defined extension. The original profile is used at every
positive argument, and matching zeroth jets preserve it at zero as well.-/
noncomputable def extension (a : ℝ) : ℝ → ℝ :=
  EndpointExtension.glue 0 (leftBranch a) (profile a)

/--
@isnad1 id=eq.1h2v.s4.f93c972fdfb2 from=translated src=- shape=82e8eb20 vocab=5fa904fa
-/
theorem extension_eq_profile (a : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    extension a z = profile a z :=
  EndpointExtension.glue_eqOn_right (leftBranch_zero a) hz

/--
@isnad1 id=eq.1h2v.s4.735fa9c67f4a from=translated src=- shape=ea526195 vocab=c543f692
-/
theorem extension_eq_leftBranch (a : ℝ) {z : ℝ} (hz : z ≤ 0) :
    extension a z = leftBranch a z := EndpointExtension.glue_eq_left hz

/--
@isnad1 id=eq.1h1v.s4.08bbdea40843 from=translated src=- shape=cb752352 vocab=05ed50a1
-/
theorem extension_zero {a : ℝ} (ha : 1 < a) : extension a 0 = 1 := by
  rw [extension_eq_profile a le_rfl, profile_zero ha]

/--
@isnad1 id=lt.2h2v.s5.49800f8296e2 from=translated src=- shape=42f03e2c vocab=08162a37
-/
theorem extension_pos {a z : ℝ} (ha : 1 < a) (hz : 0 ≤ z) :
    0 < extension a z := by
  rw [extension_eq_profile a hz]
  exact profile_pos ha hz

/--
@isnad1 id=eq.1h2v.s4.b82b7bfc008a from=translated src=- shape=5c69716b vocab=9a0fd20f
-/
theorem extension_zero_of_le_neg_one (a : ℝ) {z : ℝ} (hz : z ≤ -1) :
    extension a z = 0 := by
  rw [extension_eq_leftBranch a (by linarith)]
  exact BorelExtension.extension_zero_of_one_le_abs (endpointJet a)
    ((by linarith : (1 : ℝ) ≤ -z).trans (neg_le_abs z))

/-! ## Global fixed-order derivative bounds -/

/-- The convergent majorant from the actual Borel construction.-/
noncomputable def leftBound (a : ℝ) (n : ℕ) : ℝ :=
  ∑' j : ℕ, BorelExtension.majorant (endpointJet a) n j

/--
@isnad1 id=le.0h3v.s5.306f8f778525 from=translated src=- shape=28f92eec vocab=54261724
-/
theorem leftBranch_derivative_bound (a : ℝ) (n : ℕ) (z : ℝ) :
    ‖iteratedDeriv n (leftBranch a) z‖ ≤ leftBound a n := by
  rw [leftBranch, BorelExtension.iteratedDeriv_extension]
  exact tsum_of_norm_bounded (BorelExtension.majorant_summable (endpointJet a) n).hasSum
    (fun j => BorelExtension.norm_iteratedDeriv_term_le_majorant (endpointJet a) n j z)

/--
@isnad1 id=le.0h2v.s4.32907261f00f from=translated src=- shape=25b8bdde vocab=e7496cac
-/
theorem leftBound_nonneg (a : ℝ) (n : ℕ) : 0 ≤ leftBound a n :=
  (norm_nonneg _).trans (leftBranch_derivative_bound a n 0)

/-- A finite bound at every fixed order, uniform over the entire real line.-/
noncomputable def derivativeBound (a : ℝ) (n : ℕ) : ℝ :=
  max (leftBound a n)
    (|(Real.Gamma a)⁻¹ * derivativeCoeff a n| * Real.Gamma (a + (n : ℝ)))

/--
@isnad1 id=le.0h2v.s4.4cced79b3a81 from=translated src=- shape=25b8bdde vocab=3c527007
-/
theorem derivativeBound_nonneg (a : ℝ) (n : ℕ) : 0 ≤ derivativeBound a n :=
  (leftBound_nonneg a n).trans (le_max_left _ _)

/-! ## Physical parameter composition -/

/-- Diffusion-parametrized profile; negative diffusion uses only the Borel
extension, never the original gamma-integral expression.-/
noncomputable def scaledProfile (a X ν : ℝ) : ℝ := extension a (2 * ν / X)

/--
@isnad1 id=eq.2h3v.s5.1716c5490710 from=translated src=- shape=3784b8f4 vocab=33efb8bd
-/
theorem scaledProfile_eq_profile (a : ℝ) {X ν : ℝ} (hX : 0 < X) (hν : 0 ≤ ν) :
    scaledProfile a X ν = profile a (2 * ν / X) :=
  extension_eq_profile a (by positivity)

noncomputable def physicalProfile (a X η : ℝ) : ℝ := scaledProfile a X (1 - η ^ 2)

/--
@isnad1 id=eq.2h3v.s6.2e6ba205ac6d from=translated src=- shape=71e1fa01 vocab=37e8f8d3
-/
theorem physicalProfile_eq_profile (a : ℝ) {X η : ℝ} (hX : 0 < X)
    (hη : η ∈ Icc (-1 : ℝ) 1) :
    physicalProfile a X η = profile a (2 * (1 - η ^ 2) / X) := by
  apply scaledProfile_eq_profile a hX
  have hp : 0 ≤ (η + 1) * (1 - η) := mul_nonneg (by linarith [hη.1]) (by linarith [hη.2])
  nlinarith

end NavierStokes.HeatProfileExtension
