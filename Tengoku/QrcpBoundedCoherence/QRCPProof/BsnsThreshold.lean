import Tengoku.QrcpBoundedCoherence.QRCPProof.Construction
import Tengoku.QrcpBoundedCoherence.QRCPProof.BsnsGrowth
import Tengoku

/-! Tengoku change notice: this file was changed by the Tengoku factory from https://github.com/frenzymath/qrcp-bounded-coherence-obstruction@9a6a1fb96d97, `QRCPProof/BsnsThreshold.lean`: removed 1 `#adaptation_note` / `set_option linter` line(s) (notes and linter settings: no declaration depends on them). What every declaration states is unchanged, and every proof is checked again by the kernel and by the tree's own build. -/


/-! # BSNS threshold existence (alpha-last form)

The back-substitution norm squared grows exponentially in `√m` while the
polynomial target grows as `m^(2e+2)`. With the alpha-last choice
`alpha = 1/(m+1)`, the `alpha²` factor on the RHS becomes `1/(m+1)²`,
effectively reducing the polynomial degree by 2.

## Main results

- `tendsto_exp_sqrt_div_rpow_nat`: exp(c√n)/n^P → ∞ along ℕ.
- `bsns_threshold_exists`: ∃ M_bsns, ∀ m ≥ M_bsns, LHS > RHS with alpha=1/(m+1).
-/
namespace Tengoku.QrcpBoundedCoherence end Tengoku.QrcpBoundedCoherence open Tengoku.QrcpBoundedCoherence
open Matrix

/-- For any `c > 0` and `P ≥ 0`, `exp(c * √n) / n^P → ∞` along ℕ.
    Follows from `Real.tendsto_exp_mul_div_rpow_atTop` via composition with √·.
@isnad1 id=tendsto.1h2v.s5.f3ede5ba1454 from=translated src=- shape=d31d8611 vocab=2388477b
-/
lemma _root_.Tengoku.QrcpBoundedCoherence.tendsto_exp_sqrt_div_rpow_nat (c : ℝ) (hc : c > 0) (P : ℝ) :
    Filter.Tendsto (fun n : ℕ => Real.exp (c * Real.sqrt n) / (n : ℝ) ^ P)
      Filter.atTop Filter.atTop := by
  have h_sqrt_tendsto : Filter.Tendsto (fun n : ℕ => Real.sqrt (n : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h_exp_div := tendsto_exp_mul_div_rpow_atTop (2 * P) c hc
  have h_comp := h_exp_div.comp h_sqrt_tendsto
  refine h_comp.congr (fun n => ?_)
  simp only [Function.comp]
  congr 1
  rw [show (2 : ℝ) * P = 2 * P from rfl,
      Real.rpow_mul (Real.sqrt_nonneg _),
      Real.rpow_two, Real.sq_sqrt (Nat.cast_nonneg n)]
-- Tengoku: root names of this library moved to Tengoku.QrcpBoundedCoherence so they do not collide with other libraries (generated)
