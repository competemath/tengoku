import Tengoku

/-! # Lemma 4: Selected Block Pressure

This file states Lemma 4 and helper lemmas from the informal blueprint
`informal/lemmas/04_selected_block_pressure.md`.

## Setup

The selected block is
```
R_+ = [ R_beta  z ]
      [   0    eta_p ]
```
where `R_beta ∈ ℝ^{m×m}` is upper triangular with positive diagonal,
`z ∈ ℝ^m`, and `eta_p > 0`.

The selected matrix is `M(Q) = R_+^T`.

Define `Z = ‖R_beta^{-1} * z‖_2^2` (the back-substitution norm squared).

## Main Result

For sufficiently large `k = m + 1`, the inverse norm of `M(Q)` satisfies:
`gamma(Q, I_piv) ≥ sqrt(Z / r)` where `r = eta_p^2`.

## Proof Strategy

1. **Singular value bound**: `R_+` is upper triangular with positive diagonal,
   hence nonsingular. For the vector `v = (-R_beta^{-1} * z, 1) ∈ ℝ^{m+1}`:
   - `R_+ * v = (0, eta_p)`
   - `‖R_+ * v‖_2^2 = eta_p^2 = r`
   - `‖v‖_2^2 = 1 + Z`
   Therefore: `sigma_min(R_+)^2 ≤ r / (1+Z)`.

2. **Inverse-norm lower bound**: Since `M(Q) = R_+^T` has the same singular
   values as `R_+`:
   `gamma(Q, I_piv)^2 = ‖M(Q)^{-1}‖_2^2 ≥ (1+Z) / r ≥ Z / r`
   Hence `gamma(Q, I_piv) ≥ sqrt(Z / r)`.

3. **Growth of Z**: The signs `sigma_t` are chosen so back-substitution paths
   reinforce. This gives:
   `Z ≥ gamma_0^2 * (eta/k) * exp(c * sqrt(k))`
   for some positive absolute constant `c`, once `k` is large.
   Key property: `Z` grows faster than every fixed polynomial in `k`.

## Naming Conventions

- `selectedBlock` : the matrix `R_+ = [R_beta z; 0 eta_p]`
- `backSubstVector` : the vector `v = (-R_beta^{-1} * z, 1)`
- `backSubstNormSq` : `Z = ‖R_beta^{-1} * z‖_2^2`
- `selectedMatrix` : `M(Q) = R_+^T`
- `gamma` : `‖M(Q)^{-1}‖_2` (inverse l2 operator norm)

## Note on Operator Norm

The l2 operator norm on matrices is provided by the scoped instance
`Matrix.Norms.L2Operator`. We use `open scoped Matrix.Norms.L2Operator`
to make `‖A‖` the spectral norm for matrices.
-/
namespace Tengoku.QrcpBoundedCoherence end Tengoku.QrcpBoundedCoherence open Tengoku.QrcpBoundedCoherence
open Filter Real Matrix BigOperators
open scoped Matrix.Norms.L2Operator

namespace QRCPProof.SelectedBlock

section Definitions

/-! ## Definitions for the Selected Block

The selected block `R_+` is an `(m+1) × (m+1)` upper-triangular block matrix:
```
R_+ = [ R_beta  z ]
      [   0    eta_p ]
```
where `R_beta` is `m × m`, `z` is `m × 1`, `0` is `1 × m`, and `eta_p` is scalar.

We represent this using `Matrix.fromBlocks` with `Fin m ⊕ Fin 1` as the index type.

All definitions and theorems in this file use the same set of section variables
to ensure type class instances are consistent.
-/

variable {m : ℕ}
  [Fintype (Fin m)] [Fintype (Fin 1)]
  [Fintype (Fin m ⊕ Fin 1)]
  [DecidableEq (Fin m)] [DecidableEq (Fin (m + 1))]
  [DecidableEq (Fin m ⊕ Fin 1)]

/-- The selected block `R_+ = [R_beta z; 0 eta_p]`.

    `R_beta` is an `m × m` upper-triangular matrix with positive diagonal.
    `z` is a vector in `ℝ^m`.
    `eta_p` is a positive scalar.-/
def selectedBlock (R_beta : Matrix (Fin m) (Fin m) ℝ)
    (z : Fin m → ℝ) (eta_p : ℝ) :
    Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks
    R_beta
    (fun i _ => z i)
    (fun _ _ => 0)
    (fun _ _ => eta_p)

/-- The special vector `v = (-R_beta^{-1} * z, 1)` used in the singular value bound.

    This vector is constructed so that `R_+ * v = (0, eta_p)`.
    The invertibility hypothesis is passed explicitly to avoid instance
    synthesis issues in theorem statements.-/
noncomputable def backSubstVector (R_beta : Matrix (Fin m) (Fin m) ℝ)
    (z : Fin m → ℝ) (_h : Invertible R_beta) : Fin m ⊕ Fin 1 → ℝ
  | Sum.inl i => (-(R_beta⁻¹ *ᵥ z) i)
  | Sum.inr _ => 1

/-- The back-substitution norm squared `Z = ‖R_beta^{-1} * z‖_2^2`.

    This quantity measures how much the back-substitution `R_beta x = z`
    amplifies the solution. It is the key quantity that grows exponentially
    in `k` due to the sign choices in the construction.-/
noncomputable def backSubstNormSq (R_beta : Matrix (Fin m) (Fin m) ℝ)
    (z : Fin m → ℝ) (_ : Invertible R_beta) : ℝ :=
  ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (R_beta⁻¹ *ᵥ z)‖ ^ 2

/-- The selected matrix `M(Q) = R_+^T`.

    This is the transpose of the selected block. It has the same singular
    values as `R_+`, so `‖M(Q)^{-1}‖ = ‖R_+^{-1}‖`.-/
def selectedMatrix (R_beta : Matrix (Fin m) (Fin m) ℝ)
    (z : Fin m → ℝ) (eta_p : ℝ) :
    Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℝ :=
  (selectedBlock R_beta z eta_p)ᵀ

end Definitions

section SingularValueBound

/-! ## Singular Value Bound

The first helper lemma establishes that the minimum singular value of `R_+`
is bounded above using the special vector `v = (-R_beta^{-1} * z, 1)`.

For any matrix `A` and nonzero vector `v`:
`σ_min(A) ≤ ‖A * v‖ / ‖v‖`

Applying this to `A = R_+` and `v = (-R_beta^{-1} * z, 1)`:
- `R_+ * v = (0, eta_p)` so `‖R_+ * v‖^2 = eta_p^2 = r`
- `‖v‖^2 = 1 + Z` where `Z = ‖R_beta^{-1} * z‖^2`

Therefore: `σ_min(R_+)^2 ≤ r / (1+Z)`.

Equivalently, in terms of the inverse norm:
`‖R_+^{-1}‖^2 ≥ (1+Z) / r`.
-/

variable {m : ℕ}
  [Fintype (Fin m)] [Fintype (Fin 1)]
  [Fintype (Fin m ⊕ Fin 1)]
  [DecidableEq (Fin m)] [DecidableEq (Fin (m + 1))]
  [DecidableEq (Fin m ⊕ Fin 1)]

end SingularValueBound

section InverseNormBound

/-! ## Inverse-Norm Lower Bound

The second helper lemma converts the singular value bound into a lower bound
on `gamma(Q, I_piv) = ‖M(Q)^{-1}‖_2`.

Since `M(Q) = R_+^T` and transpose preserves singular values:
`gamma(Q, I_piv)^2 = ‖M(Q)^{-1}‖^2 = ‖R_+^{-1}‖^2 ≥ (1+Z)/r ≥ Z/r`

Therefore: `gamma(Q, I_piv) ≥ sqrt(Z/r)`.
-/

variable {m : ℕ}
  [Fintype (Fin m)] [Fintype (Fin 1)]
  [Fintype (Fin m ⊕ Fin 1)]
  [DecidableEq (Fin m)] [DecidableEq (Fin (m + 1))]
  [DecidableEq (Fin m ⊕ Fin 1)]

omit [Fintype (Fin 1)] in
/-- Transpose preserves the l2 operator norm.

    For real matrices, `‖A^T‖ = ‖A‖`. This is because the conjugate transpose
    preserves the spectral norm, and for real matrices the conjugate transpose
    equals the transpose.
@isnad1 id=eq.0h2v.s5.db504c5200aa from=translated src=- shape=22edf4a6 vocab=12085be4
-/
theorem norm_transpose_eq_norm
    {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.l2_opNorm_conjTranspose A

omit [Fintype (Fin 1)] [DecidableEq (Fin (m + 1))] in
/-- The inverse-norm of `M(Q) = R_+^T` equals the inverse-norm of `R_+`.

    Since `M(Q) = R_+^T`, we have `M(Q)^{-1} = (R_+^{-1})^T`.
    Transpose preserves the operator norm, so `‖M(Q)^{-1}‖ = ‖R_+^{-1}‖`.
@isnad1 id=eq.0h5v.s8.7e5e576831e4 from=translated src=- shape=ce3a4841 vocab=3f36f5cd
-/
theorem selectedMatrix_inv_norm_eq
    (R_beta : Matrix (Fin m) (Fin m) ℝ)
    (z : Fin m → ℝ)
    (eta_p : ℝ)
    (_ : Invertible R_beta) :
    ‖(selectedMatrix R_beta z eta_p)⁻¹‖ = ‖(selectedBlock R_beta z eta_p)⁻¹‖ := by
  change ‖((selectedBlock R_beta z eta_p)ᵀ)⁻¹‖ = ‖(selectedBlock R_beta z eta_p)⁻¹‖
  rw [← Matrix.transpose_nonsing_inv]
  exact norm_transpose_eq_norm _

end InverseNormBound

section GrowthOfZ

/-! ## Growth of Z

The third helper lemma establishes that `Z` grows exponentially in `sqrt(k)`.

The signs `sigma_t` in the construction of `R_beta` are chosen so that the
upper-triangular back-substitution paths reinforce rather than cancel. The
resulting path-count estimate gives a lower bound of the form:

`Z ≥ gamma_0^2 * (eta/k) * exp(c * sqrt(k))`

for some positive absolute constant `c`, once `k` is large.

The exact value of `c` is not important for the final obstruction. What matters
is that `Z` grows faster than every fixed polynomial in `k`.
-/

variable {m : ℕ}
  [Fintype (Fin m)] [Fintype (Fin 1)]
  [Fintype (Fin m ⊕ Fin 1)]
  [DecidableEq (Fin m)] [DecidableEq (Fin (m + 1))]
  [DecidableEq (Fin m ⊕ Fin 1)]

end GrowthOfZ

end QRCPProof.SelectedBlock
-- Tengoku: root names of this library moved to Tengoku.QrcpBoundedCoherence so they do not collide with other libraries (generated)
