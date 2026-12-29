import Tengoku.QrcpBoundedCoherence.QRCPProof.Construction
import Tengoku.QrcpBoundedCoherence.QRCPProof.SelectedBlockPressure
import Tengoku

/-! Tengoku change notice: this file was changed by the Tengoku factory from https://github.com/frenzymath/qrcp-bounded-coherence-obstruction@9a6a1fb96d97, `QRCPProof/BsnsGrowth.lean`: removed 1 `#adaptation_note` / `set_option linter` line(s) (notes and linter settings: no declaration depends on them). What every declaration states is unchanged, and every proof is checked again by the kernel and by the tree's own build. -/


/-! # BackSubstNormSq growth estimate

This file provides the key growth estimate: `backSubstNormSq / r` eventually
dominates `(B * k^e)^2 * (2(m+1)(m+2))` for sufficiently large `m`.

The back-substitution vector x = R_beta^{-1} z has entries satisfying the
sigma-independent recurrence y_i = (s/4) + (s/2)*S_{i+1} (where y_i = sigma_i * x_i,
S_i = sum_{j>=i} y_j), giving exponential growth with factor rho = 1 + s/2.
The structural hypothesis `hm_bsns` asserts that `m` is large enough for
the exponential factor (rho/epsilon)^{2(m-2)} to dominate the polynomial target.
-/
namespace Tengoku.QrcpBoundedCoherence end Tengoku.QrcpBoundedCoherence open Tengoku.QrcpBoundedCoherence
open Matrix

noncomputable def _root_.Tengoku.QrcpBoundedCoherence.rho_over_eps (gp : GlobalParams) : ℝ :=
  (1 + gp.s / 2) / gp.epsilon

/-! ## Back-substitution entry lower bound

The back-substitution vector x = R_beta^{-1} z satisfies R_beta x = z.
Setting y_i = sigma_i * x_i eliminates the sign dependence; the y_i satisfy:
- y_{m-1} = (1/4)*sqrt(15/16)
- y_i = s/4 + (s/2)*sum_{j>i} y_j  for i < m-1

Defining partial sums S_i = sum_{j>=i} y_j:
  S_i = s/4 + (1+s/2)*S_{i+1}

By induction: S_i >= rho^{m-1-i} * S_{m-1} where rho = 1+s/2.
Hence y_0 >= (s/2)*rho^{m-2}*y_{m-1}, giving:
  sum x_i^2 = sum y_i^2 >= y_0^2 >= (s/2)^2 * rho^{2(m-2)} * 15/256
-/

/-- The sign-adjusted back-substitution entry: y_i = sigma_i * x_i where x = R_beta^{-1} * z.
    Since sigma_i in {+1,-1}, we have x_i^2 = y_i^2 and the y_i satisfy a sigma-independent
    recurrence that yields exponential growth.-/
noncomputable def _root_.Tengoku.QrcpBoundedCoherence.y_entry (gp : GlobalParams) [Invertible gp.R_beta] (i : Fin gp.m) : ℝ :=
  gp.sigma i * (gp.R_beta⁻¹ *ᵥ gp.z) i
-- Tengoku: root names of this library moved to Tengoku.QrcpBoundedCoherence so they do not collide with other libraries (generated)
