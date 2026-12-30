import Tengoku.Nlalib.NLAlib.Matrix.Functions.VariationalTraceExp

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Convexity of the Hermitian trace exponential

The proved Gibbs variational formula expresses the trace exponential as the
greatest of affine scores. This gives finite Jensen without differentiating
matrix eigenvectors. Supports operator re-derivation `sh:convex-sampling`.
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
namespace Tengoku.Nlalib.NLAlib

/-- Hermitian matrices form a convex real set.
Source: closure under real scalar linear combinations; supports `srht-ose`.
@isnad1 id=convex.0h1v.s6.260907d0286f from=translated src=- shape=de44fefe vocab=6e15dd10
-/
theorem convex_set_isHermitian {d : ℕ} :
    Convex ℝ {H : Matrix (Fin d) (Fin d) ℂ | H.IsHermitian} := by
  intro H hH K hK a b ha hb _
  exact (hH.smul (.of_nonneg ha)).add (hK.smul (.of_nonneg hb))

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
