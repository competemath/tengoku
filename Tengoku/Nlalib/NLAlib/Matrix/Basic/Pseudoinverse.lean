import Tengoku.Nlalib.NLAlib.Matrix.Norms.Core
import Tengoku.Seed.LinearAlgebra.Matrix.Rank

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/
/-!
# Pseudoinverses

Full-rank special cases of the Moore–Penrose pseudoinverse, as the sources use them, over any
`RCLike` field `𝕜` (ℝ or ℂ):

* `NLAlib.pinvL G = (Gᴴ G)⁻¹ Gᴴ`, equal to `G†` when `G` has full column rank;
* `NLAlib.pinvR G = Gᴴ (G Gᴴ)⁻¹`, equal to `G†` when `G` has full row rank.

At `𝕜 = ℝ` these are definitionally the transpose forms `(Gᵀ G)⁻¹ Gᵀ` and `Gᵀ (G Gᵀ)⁻¹`; in real
proofs `rw [pinvL, Matrix.conjTranspose_eq_transpose_of_trivial]` unfolds to the transpose form.

Mathlib's `⁻¹` on matrices is total (it returns `0` on singular input), so these are honest
definitions; the only property most arguments use is the one-sided inverse identity, which
holds under the corresponding `IsUnit` hypothesis. The general Moore–Penrose definition with
the four Penrose identities is atlas target `pseudoinverse`.

Proved here for the full-rank cases (HMT 2011 §A.2, Horn–Johnson §7.3):

* `pinvL_conjTranspose`, `pinvL_transpose` and their `pinvR` twins: `(G⁺)ᴴ = (Gᴴ)⁺` and
  `(G⁺)ᵀ = (Gᵀ)⁺`, with left and right swapped;
* the Penrose identities `G G⁺ G = G`, `G⁺ G G⁺ = G⁺` for both `pinvL` and `pinvR`;
* `G G⁺` (resp. `G⁺ G`) is Hermitian and idempotent, i.e. an orthogonal projector;
* `frobSq_pinvR_eq_trace_inv : ‖G†‖_F² = Re tr (G Gᴴ)⁻¹` and its column-rank twin.

Lemmas with an invertibility hypothesis take `IsUnit (Gᴴ * G)` (resp. `IsUnit (G * Gᴴ)`). Over `ℝ`
a hypothesis `IsUnit (Gᵀ * G)` is accepted definitionally; when `G` is a compound matrix such as
`Ψᵀ * Q`, name it (`pinvL_mul (G := Ψᵀ * Q) h`), otherwise Lean solves `?Gᴴ =?= (Ψᵀ * Q)ᵀ` by
unfolding and `rw` no longer finds `pinvL (Ψᵀ * Q)`.

Atlas: `pseudoinverse`.
-/

noncomputable section
namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib 
open scoped Matrix

namespace Tengoku.Nlalib.NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [Fintype n]

/-- Left pseudoinverse `(Gᴴ G)⁻¹ Gᴴ` (at `𝕜 = ℝ`: `(Gᵀ G)⁻¹ Gᵀ`), the Moore–Penrose inverse of a
matrix of full column rank. Junk value `0` when `Gᴴ G` is singular (Mathlib's `A⁻¹ = 0`); the
theorems take `IsUnit (Gᴴ * G)`. HMT 2011, §A.2.
atlas: pseudoinverse-/
def pinvL [DecidableEq n] (G : Matrix m n 𝕜) : Matrix n m 𝕜 := (Gᴴ * G)⁻¹ * Gᴴ

/-- Right pseudoinverse `Gᴴ (G Gᴴ)⁻¹` (at `𝕜 = ℝ`: `Gᵀ (G Gᵀ)⁻¹`), the Moore–Penrose inverse of a
matrix of full row rank. Junk value `0` when `G Gᴴ` is singular (Mathlib's `A⁻¹ = 0`); the
theorems take `IsUnit (G * Gᴴ)`. HMT 2011, §A.2.
atlas: pseudoinverse-/
def pinvR [DecidableEq m] (G : Matrix m n 𝕜) : Matrix n m 𝕜 := Gᴴ * (G * Gᴴ)⁻¹

/-! ### One-sided inverse identities -/

/-- The left pseudoinverse is a left inverse when `Gᴴ G` is invertible: `G⁺ G = 1`.
atlas: pseudoinverse
@isnad1 id=eq.1h4v.s8.31b54113446a from=translated src=- shape=4ea43f10 vocab=4762d559
-/
theorem pinvL_mul [DecidableEq n] {G : Matrix m n 𝕜}
    (h : IsUnit (Gᴴ * G)) : pinvL G * G = 1 := by
  unfold pinvL
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h)]

/-- The right pseudoinverse is a right inverse when `G Gᴴ` is invertible: `G G⁺ = 1`.
atlas: pseudoinverse
@isnad1 id=eq.1h4v.s8.d8e58c0bcdad from=translated src=- shape=3408a6ba vocab=dba7b38c
-/
theorem mul_pinvR [DecidableEq m] {G : Matrix m n 𝕜}
    (h : IsUnit (G * Gᴴ)) : G * pinvR G = 1 := by
  unfold pinvR
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h)]

/-! ### Conjugate transposes and transposes -/

/-- `((GᴴG)⁻¹Gᴴ)ᴴ = G(GᴴG)⁻¹`, i.e. `(pinvL G)ᴴ = pinvR Gᴴ`. Holds unconditionally (both sides
are `G (GᴴG)⁻¹` with Mathlib's total inverse). HMT 2011 §A.2; atlas `pseudoinverse`.
@isnad1 id=eq.0h4v.s7.f57ae1bf2c7a from=translated src=- shape=39f893d9 vocab=365a0578
-/
theorem pinvL_conjTranspose [DecidableEq n] (G : Matrix m n 𝕜) : (pinvL G)ᴴ = pinvR Gᴴ := by
  unfold pinvL pinvR
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

/-- `(pinvR G)ᴴ = pinvL Gᴴ`. Holds unconditionally. HMT 2011 §A.2; atlas `pseudoinverse`.
@isnad1 id=eq.0h4v.s7.cd77e024d117 from=translated src=- shape=7869845e vocab=365a0578
-/
theorem pinvR_conjTranspose [DecidableEq m] (G : Matrix m n 𝕜) : (pinvR G)ᴴ = pinvL Gᴴ := by
  unfold pinvL pinvR
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

/-- `(pinvL G)ᵀ = pinvR Gᵀ` (both sides are `Ḡ (Gᵀ Ḡ)⁻¹`). Holds unconditionally, over any
`RCLike` field. HMT 2011 §A.2; atlas `pseudoinverse`.
atlas: pseudoinverse
@isnad1 id=eq.0h4v.s5.5f2be01b870b from=translated src=- shape=39f893d9 vocab=d7a746cd
-/
theorem pinvL_transpose [DecidableEq n] (G : Matrix m n 𝕜) : (pinvL G)ᵀ = pinvR Gᵀ := by
  unfold pinvL pinvR
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
    Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]

/-- `(pinvR G)ᵀ = pinvL Gᵀ`. Holds unconditionally, over any `RCLike` field. HMT 2011 §A.2;
atlas `pseudoinverse`.
@isnad1 id=eq.0h4v.s5.cce24fb942c1 from=translated src=- shape=7869845e vocab=d7a746cd
-/
theorem pinvR_transpose [DecidableEq m] (G : Matrix m n 𝕜) : (pinvR G)ᵀ = pinvL Gᵀ := by
  unfold pinvL pinvR
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
    Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]

/-! ### Penrose identities -/

/-- Penrose identity `G G⁺ G = G` for the left pseudoinverse (full column rank).
Horn–Johnson §7.3; atlas `pseudoinverse`.
atlas: pseudoinverse
@isnad1 id=eq.1h4v.s8.4833b56e91f9 from=translated src=- shape=8820eaec vocab=4762d559
-/
theorem mul_pinvL_mul [DecidableEq n] {G : Matrix m n 𝕜}
    (h : IsUnit (Gᴴ * G)) : G * pinvL G * G = G := by
  rw [Matrix.mul_assoc, pinvL_mul h, Matrix.mul_one]

/-- Penrose identity `G⁺ G G⁺ = G⁺` for the left pseudoinverse (full column rank).
Horn–Johnson §7.3; atlas `pseudoinverse`.
atlas: pseudoinverse
@isnad1 id=eq.1h4v.s8.7f9466bc46ae from=translated src=- shape=3935632b vocab=4762d559
-/
theorem pinvL_mul_pinvL [DecidableEq n] {G : Matrix m n 𝕜}
    (h : IsUnit (Gᴴ * G)) : pinvL G * G * pinvL G = pinvL G := by
  rw [pinvL_mul h, Matrix.one_mul]

/-- Penrose identity `G G⁺ G = G` for the right pseudoinverse (full row rank).
Horn–Johnson §7.3; atlas `pseudoinverse`.
@isnad1 id=eq.1h4v.s8.5b45350f0467 from=translated src=- shape=18bd5bfc vocab=dba7b38c
-/
theorem mul_pinvR_mul [DecidableEq m] {G : Matrix m n 𝕜}
    (h : IsUnit (G * Gᴴ)) : G * pinvR G * G = G := by
  rw [mul_pinvR h, Matrix.one_mul]

/-- Penrose identity `G⁺ G G⁺ = G⁺` for the right pseudoinverse (full row rank).
Horn–Johnson §7.3; atlas `pseudoinverse`.
@isnad1 id=eq.1h4v.s8.4f62955ef48c from=translated src=- shape=05cca216 vocab=dba7b38c
-/
theorem pinvR_mul_pinvR [DecidableEq m] {G : Matrix m n 𝕜}
    (h : IsUnit (G * Gᴴ)) : pinvR G * G * pinvR G = pinvR G := by
  rw [Matrix.mul_assoc, mul_pinvR h, Matrix.mul_one]

/-! ### Orthogonal projectors `G G⁺` and `G⁺ G` -/

/-- `G (GᴴG)⁻¹ Gᴴ` is Hermitian (unconditionally). Penrose identity `(GG⁺)ᴴ = GG⁺`;
HMT 2011 §A.2; atlas `pseudoinverse`.
atlas: pseudoinverse
@isnad1 id=ishermit.0h4v.s7.3f0fe2f85191 from=translated src=- shape=659888ba vocab=7eb80113
-/
theorem mul_pinvL_isHermitian [DecidableEq n] (G : Matrix m n 𝕜) :
    (G * pinvL G).IsHermitian := by
  unfold Matrix.IsHermitian pinvL
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- `Gᴴ (GGᴴ)⁻¹ G` is Hermitian (unconditionally). Penrose identity `(G⁺G)ᴴ = G⁺G`;
HMT 2011 §A.2; atlas `pseudoinverse`.
@isnad1 id=ishermit.0h4v.s7.620269951089 from=translated src=- shape=2122b055 vocab=49de4d2f
-/
theorem pinvR_mul_isHermitian [DecidableEq m] (G : Matrix m n 𝕜) :
    (pinvR G * G).IsHermitian := by
  unfold Matrix.IsHermitian pinvR
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- `G (GᴴG)⁻¹ Gᴴ` is idempotent when `GᴴG` is invertible, so it is the orthogonal projector
onto `range G`. HMT 2011 §A.2; atlas `pseudoinverse`.
atlas: pseudoinverse
@isnad1 id=isidempo.1h4v.s8.8f31a187aa7c from=translated src=- shape=65535137 vocab=0bfc6efd
-/
theorem mul_pinvL_isIdempotentElem [DecidableEq n]
    {G : Matrix m n 𝕜} (h : IsUnit (Gᴴ * G)) : IsIdempotentElem (G * pinvL G) := by
  unfold IsIdempotentElem
  rw [← Matrix.mul_assoc, mul_pinvL_mul h]

/-- `Gᴴ (GGᴴ)⁻¹ G` is idempotent when `GGᴴ` is invertible, so it is the orthogonal projector
onto `range Gᴴ`. HMT 2011 §A.2; atlas `pseudoinverse`.
@isnad1 id=isidempo.1h4v.s8.6e7c180a26cd from=translated src=- shape=0096ad11 vocab=eb1b8cf4
-/
theorem pinvR_mul_isIdempotentElem [DecidableEq m]
    {G : Matrix m n 𝕜} (h : IsUnit (G * Gᴴ)) : IsIdempotentElem (pinvR G * G) := by
  unfold IsIdempotentElem
  rw [← Matrix.mul_assoc, pinvR_mul_pinvR h]

/-- The trivial projector `pinvL G * G = 1` is Hermitian when `Gᴴ G` is invertible. Recorded for
completeness of the four Penrose identities for `pinvL`. Atlas `pseudoinverse`.
@isnad1 id=ishermit.1h4v.s8.3cad2c1aa78c from=translated src=- shape=2e77083c vocab=e8d4f7dd
-/
theorem pinvL_mul_isHermitian [DecidableEq n] {G : Matrix m n 𝕜} (h : IsUnit (Gᴴ * G)) :
    (pinvL G * G).IsHermitian := by
  rw [pinvL_mul h]; exact Matrix.isHermitian_one

/-- The trivial projector `G * pinvR G = 1` is Hermitian when `G Gᴴ` is invertible. Recorded for
completeness of the four Penrose identities for `pinvR`. Atlas `pseudoinverse`.
@isnad1 id=ishermit.1h4v.s8.d5539e7a58a5 from=translated src=- shape=a0c0f7f1 vocab=68cc02e0
-/
theorem mul_pinvR_isHermitian [DecidableEq m] {G : Matrix m n 𝕜} (h : IsUnit (G * Gᴴ)) :
    (G * pinvR G).IsHermitian := by
  rw [mul_pinvR h]; exact Matrix.isHermitian_one

/-! ### Full row rank -/

/-! ### Frobenius norm of the pseudoinverse -/

/-- `‖G†‖_F² = Re tr (G Gᴴ)⁻¹` for every matrix `G` over `𝕜`, with `G† = pinvR G`. If `G Gᴴ` is
singular both sides are `0`, by Mathlib's convention `A⁻¹ = 0`. The identity behind the Gaussian
inverse-moment results (HMT 2011 §A.2, proof of Prop 10.1). Atlas `pseudoinverse`.
atlas: pseudoinverse, pinv-frob-moment
@isnad1 id=eq.0h4v.s8.bc264c6761c5 from=translated src=- shape=4ab428df vocab=7016941f
-/
theorem frobSq_pinvR_eq_trace_inv [DecidableEq m] (G : Matrix m n 𝕜) :
    frobSq (pinvR G) = RCLike.re ((G * Gᴴ)⁻¹).trace := by
  by_cases h : IsUnit (G * Gᴴ)
  · have hd := (Matrix.isUnit_iff_isUnit_det _).mp h
    have hherm : ((G * Gᴴ)⁻¹)ᴴ = (G * Gᴴ)⁻¹ := by
      rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    unfold frobSq pinvR
    rw [frobInner_eq_trace, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hherm,
      Matrix.mul_assoc, ← Matrix.mul_assoc G, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]
  · have h0 : (G * Gᴴ)⁻¹ = 0 :=
      Matrix.nonsing_inv_apply_not_isUnit _ (by rwa [← Matrix.isUnit_iff_isUnit_det])
    have hp : pinvR G = 0 := by simp [pinvR, h0]
    rw [h0, hp, Matrix.trace_zero, frobSq_zero, map_zero]

/-- `‖G†‖_F² = Re tr (Gᴴ G)⁻¹` for every matrix `G` over `𝕜`, with `G† = pinvL G` (both sides
are `0` when `Gᴴ G` is singular). HMT 2011 §A.2; atlas `pseudoinverse`.
@isnad1 id=eq.0h4v.s8.3e3436f69c7f from=translated src=- shape=5a901e61 vocab=ee1e9e97
-/
theorem frobSq_pinvL_eq_trace_inv [DecidableEq n] (G : Matrix m n 𝕜) :
    frobSq (pinvL G) = RCLike.re ((Gᴴ * G)⁻¹).trace := by
  by_cases h : IsUnit (Gᴴ * G)
  · have hd := (Matrix.isUnit_iff_isUnit_det _).mp h
    have hherm : ((Gᴴ * G)⁻¹)ᴴ = (Gᴴ * G)⁻¹ := by
      rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    unfold frobSq pinvL
    rw [frobInner_eq_trace, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hherm,
      Matrix.trace_mul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc Gᴴ, Matrix.mul_nonsing_inv _ hd,
      Matrix.mul_one]
  · have h0 : (Gᴴ * G)⁻¹ = 0 :=
      Matrix.nonsing_inv_apply_not_isUnit _ (by rwa [← Matrix.isUnit_iff_isUnit_det])
    have hp : pinvL G = 0 := by simp [pinvL, h0]
    rw [h0, hp, Matrix.trace_zero, frobSq_zero, map_zero]

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
