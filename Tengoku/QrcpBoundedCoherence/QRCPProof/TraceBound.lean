import Tengoku.QrcpBoundedCoherence.QRCPProof.Construction
import Tengoku

/-! Tengoku change notice: this file was changed by the Tengoku factory from https://github.com/frenzymath/qrcp-bounded-coherence-obstruction@9a6a1fb96d97, `QRCPProof/TraceBound.lean`: removed 2 `#adaptation_note` / `set_option linter` line(s) (notes and linter settings: no declaration depends on them). What every declaration states is unchanged, and every proof is checked again by the kernel and by the tree's own build. -/

/-! # Trace lower bound for M_rem

This file provides a lower bound on `trace(M_rem)` that is used in the
main obstruction theorem to show that the eigenvalue sum (= trace) is
large enough.

The key bound is:
  trace(M_rem) >= m - m * alpha^2 * (1 + eta/2) - alpha^2 * (eta/4 + 15/128)

which follows from upper-bounding ||R_beta||_F^2 and kappa_z * ||z||^2.
-/

namespace Tengoku.QrcpBoundedCoherence end Tengoku.QrcpBoundedCoherence open Tengoku.QrcpBoundedCoherence
open Matrix Tengoku.QrcpBoundedCoherence.GlobalParams

namespace Tengoku.QrcpBoundedCoherence.GlobalParams

variable (p : GlobalParams)

-- -----------------------------------------------------------------------
-- Basic helpers
-- -----------------------------------------------------------------------

/--
@isnad1 id=le.0h1v.s3.74a8d135755e from=translated src=- shape=a311c14d vocab=61117cf0
-/
lemma epsilon_le_one : p.epsilon ≤ 1 := by
  unfold epsilon; rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [p.heta_pos]) (by positivity)

/--
@isnad1 id=lt.0h1v.s3.1d791e181804 from=translated src=- shape=a311c14d vocab=b2f2743c
-/
lemma epsilon_pos' : p.epsilon > 0 := Real.exp_pos _

end Tengoku.QrcpBoundedCoherence.GlobalParams
-- Tengoku: root names of this library moved to Tengoku.QrcpBoundedCoherence so they do not collide with other libraries (generated)
