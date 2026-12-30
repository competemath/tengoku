import Tengoku.Nlalib.NLAlib.Matrix.Norms.SpectralNormBounds

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Reindexing invariance of the matrix norms

Relabeling rows and columns by equivalences `m ≃ p`, `n ≃ q` (`Matrix.reindex`) preserves
`frobInner`, `frobSq`, `frobNorm` and `specNorm`; empty index types are allowed. These are the
transports used to move `Fin`-indexed results to arbitrary finite index types.

Source: Horn–Johnson §5.6. Atlas: `norms-frob-spec`.
-/

noncomputable section
namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib 
open scoped Matrix

namespace Tengoku.Nlalib.NLAlib

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
variable {𝕜 : Type*} [RCLike 𝕜]

/-- Relabeling rows and columns preserves the full sesquilinear trace
pairing, including its imaginary part over `ℂ`.
@isnad1 id=eq.0h9v.s8.132cc813c7be from=translated src=- shape=81a60385 vocab=6182faab
-/
theorem trace_conjTranspose_mul_reindex (A B : Matrix m n 𝕜)
    (em : m ≃ p) (en : n ≃ q) :
    ((A.reindex em en)ᴴ * B.reindex em en).trace = (Aᴴ * B).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  calc
    (∑ j : q, ∑ i : p, star (A (em.symm i) (en.symm j)) * B (em.symm i) (en.symm j)) =
        ∑ j : n, ∑ i : p, star (A (em.symm i) j) * B (em.symm i) j :=
      en.symm.sum_comp (fun j => ∑ i : p, star (A (em.symm i) j) * B (em.symm i) j)
    _ = ∑ j : n, ∑ i : m, star (A i j) * B i j :=
      Finset.sum_congr rfl (fun j _ => em.symm.sum_comp (fun i => star (A i j) * B i j))

/-- Relabeling rows and columns preserves the Frobenius pairing, over `ℝ` or `ℂ`.
@isnad1 id=eq.0h9v.s7.f85dae986d4b from=translated src=- shape=e79b5574 vocab=37cb301f
-/
theorem frobInner_reindex (A B : Matrix m n 𝕜) (em : m ≃ p) (en : n ≃ q) :
    frobInner (A.reindex em en) (B.reindex em en) = frobInner A B := by
  simp only [frobInner, Matrix.reindex_apply, Matrix.submatrix_apply]
  congr 1
  calc
    (∑ i : p, ∑ j : q, star (A (em.symm i) (en.symm j)) * B (em.symm i) (en.symm j)) =
        ∑ i : m, ∑ j : q, star (A i (en.symm j)) * B i (en.symm j) :=
      em.symm.sum_comp (fun i => ∑ j : q, star (A i (en.symm j)) * B i (en.symm j))
    _ = ∑ i : m, ∑ j : n, star (A i j) * B i j :=
      Finset.sum_congr rfl (fun i _ => en.symm.sum_comp (fun j => star (A i j) * B i j))

/-- Relabeling rows and columns preserves the squared Frobenius norm, over `ℝ` or `ℂ`.
Horn–Johnson §5.6; atlas `norms-frob-spec`. Empty indices are allowed.
@isnad1 id=eq.0h8v.s6.f9b6fe669965 from=translated src=- shape=396fe237 vocab=02acdcfd
-/
theorem frobSq_reindex (A : Matrix m n 𝕜) (em : m ≃ p) (en : n ≃ q) :
    frobSq (A.reindex em en) = frobSq A :=
  frobInner_reindex A A em en

open scoped Matrix.Norms.L2Operator in
/-- Relabeling rows and columns preserves the Frobenius norm, over `ℝ` or `ℂ`.
Horn–Johnson §5.6; atlas `norms-frob-spec`.
@isnad1 id=eq.0h8v.s6.0c89278fcdef from=translated src=- shape=396fe237 vocab=23473a94
-/
theorem frobNorm_reindex (A : Matrix m n 𝕜) (em : m ≃ p) (en : n ≃ q) :
    frobNorm (A.reindex em en) = frobNorm A := by
  rw [frobNorm, frobNorm, frobSq_reindex]

open scoped Matrix.Norms.L2Operator in
private theorem reindex_frame_orth [DecidableEq m] (em : m ≃ p) :
    ((1 : Matrix m m 𝕜).submatrix em.symm id)ᴴ *
      (1 : Matrix m m 𝕜).submatrix em.symm id = 1 := by
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  simpa only [Matrix.submatrix_id_id, Matrix.mul_one] using
    Matrix.submatrix_mul_equiv (1 : Matrix m m 𝕜) (1 : Matrix m m 𝕜)
      id em.symm id

open scoped Matrix.Norms.L2Operator in
/-- Equivalent row and column labels preserve the spectral norm, by
unitary permutation frames; over `ℝ` or `ℂ`. Horn–Johnson §5.6; atlas `norms-frob-spec`.
@isnad1 id=eq.0h8v.s7.d806a7c413c9 from=translated src=- shape=f6756763 vocab=2f362628
-/
theorem specNorm_reindex [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]
    (A : Matrix m n 𝕜) (em : m ≃ p) (en : n ≃ q) :
    specNorm (A.reindex em en) = specNorm A := by
  let P : Matrix p m 𝕜 := (1 : Matrix m m 𝕜).submatrix em.symm id
  let Q : Matrix q n 𝕜 := (1 : Matrix n n 𝕜).submatrix en.symm id
  have hP : Pᴴ * P = 1 := reindex_frame_orth em
  have hQ : Qᴴ * Q = 1 := reindex_frame_orth en
  have hleft : P * A = A.submatrix em.symm id := by
    simpa only [P, Equiv.refl_symm, Equiv.coe_refl, Function.id_comp, Function.comp_id] using
      Matrix.one_submatrix_mul em.symm (Equiv.refl m) A
  have hright : (A.submatrix em.symm id) * Qᴴ = A.reindex em en := by
    rw [show Qᴴ = (1 : Matrix n n 𝕜).submatrix id en.symm by
      simp only [Q, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]]
    simpa only [Matrix.reindex_apply, Matrix.submatrix_submatrix, Equiv.refl_symm, Equiv.coe_refl,
      Function.id_comp, Function.comp_id] using
      Matrix.mul_submatrix_one (Equiv.refl n) en.symm (A.submatrix em.symm id)
  rw [← hright, ← hleft,
    specNorm_mul_conjTranspose_right_of_hasOrthonormalCols hQ,
    specNorm_mul_left_of_hasOrthonormalCols hP]

/-- Equivalent row, middle, and column labels commute with rectangular matrix
multiplication. Mathlib's submatrix multiplication transport; supports
`wedin-sin-theta` on arbitrary finite coordinate labels.
@isnad1 id=eq.0h11v.s8.eb44d3f3984a from=translated src=- shape=e32a4066 vocab=45a1dcab
-/
theorem mul_reindex {m n p m' n' p' : Type*} [Fintype n] [Fintype n']
    (A : Matrix m n ℝ) (B : Matrix n p ℝ)
    (em : m ≃ m') (en : n ≃ n') (ep : p ≃ p') :
    (A * B).reindex em ep = A.reindex em en * B.reindex en ep := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
