import Tengoku.Seed.Analysis.RCLike.Basic
import Tengoku.Seed.LinearAlgebra.Matrix.Hermitian

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/
/-!
# Orthonormal columns and the projection residual

The two definitions every layer uses, placed upstream of `Matrix/Norms` so that norm lemmas can
take `HasOrthonormalCols` hypotheses instead of raw `Pᴴ * P = 1` (F4, decision D1).

* `NLAlib.HasOrthonormalCols Q`: `Qᴴ Q = I` (at `𝕜 = ℝ`: `Qᵀ Q = I`, definitionally).
* `NLAlib.projResidual Q A = A − Q (Qᴴ A) = (I − QQᴴ) A`, the part of `A` outside `range Q`
  (an orthogonal projection only when `Q` has orthonormal columns; not the linear-system
  residual `b − Ax`).

Projectors, Pythagoras and completions are in `Matrix/Subspaces/Projections.lean`.
-/
namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
open scoped Matrix

namespace Tengoku.Nlalib.NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {m n q : Type*} [Fintype m] [Fintype n] [Fintype q]

/-- `Q` has orthonormal columns: `Qᴴ Q = I` (at `𝕜 = ℝ` this is `Qᵀ Q = I` by definition).
atlas: orthonormal-columns-def-/
def HasOrthonormalCols [DecidableEq q] (Q : Matrix m q 𝕜) : Prop := Qᴴ * Q = 1

/-- The projection residual of `A` with respect to `Q`: `A − Q (Qᴴ A) = (I − QQᴴ) A`. For `Q`
with orthonormal columns this is the component of `A` orthogonal to `range Q`; for other `Q` it
is just this matrix. Not the linear-system residual `b − Ax`.
atlas: residual-def-/
def projResidual (Q : Matrix m q 𝕜) (A : Matrix m n 𝕜) : Matrix m n 𝕜 := A - Q * (Qᴴ * A)

omit [Fintype q] in
/-- Eliminator for `HasOrthonormalCols`: `Qᴴ Q = I`.
@isnad1 id=eq.1h4v.s7.b2125fa93875 from=translated src=- shape=9ea443d2 vocab=a150a635
-/
theorem HasOrthonormalCols.conjTranspose_mul_self [DecidableEq q] {Q : Matrix m q 𝕜}
    (hQ : HasOrthonormalCols Q) : Qᴴ * Q = 1 := hQ

omit [Fintype q] in
/-- `HasOrthonormalCols Q` unfolded: `Qᴴ Q = I`.
@isnad1 id=iff.0h4v.s7.788845fb074c from=translated src=- shape=755e86ab vocab=a150a635
-/
theorem hasOrthonormalCols_iff_conjTranspose_mul_self [DecidableEq q] {Q : Matrix m q 𝕜} :
    HasOrthonormalCols Q ↔ Qᴴ * Q = 1 := Iff.rfl

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
