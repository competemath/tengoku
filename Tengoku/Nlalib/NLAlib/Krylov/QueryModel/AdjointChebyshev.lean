import Tengoku.Nlalib.NLAlib.Krylov.QueryModel.Program
import Tengoku.Nlalib.NLAlib.Krylov.QueryModel.ChebyshevArithmetic
import Tengoku.Nlalib.NLAlib.Matrix.Functions.PolynomialVectors
import Tengoku.Seed.LinearAlgebra.Complex.Module

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Chebyshev vectors through matrix and adjoint products

One real- or imaginary-part product takes two primitive queries. Two recurrences
through degree `M` therefore take exactly `4M` queries. The strategy is chosen
before receiving the matrix oracle, and includes the mode-zero normalization.
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
set_option backward.isDefEq.respectTransparency false
open scoped Matrix
open Polynomial
namespace Tengoku.Nlalib.NLAlib
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A query marked `false` applies the matrix; `true` applies its adjoint.-/
def matrixAdjointOracle (A : Matrix n n ℂ) (query : Bool × (n → ℂ)) : n → ℂ :=
  if query.1 then Aᴴ *ᵥ query.2 else A *ᵥ query.2

/-- One Hermitian-component product implemented by two charged primitive queries.-/
def hermitianPartProductProgram (imaginary : Bool) (x : n → ℂ) :
    QueryProgram (Bool × (n → ℂ)) (n → ℂ) (n → ℂ) 2 :=
  .query (false,x) fun y => .query (true,x) fun z =>
    .pure (if imaginary then (-Complex.I / 2) • (y-z) else (1/2 : ℂ) • (y+z))

omit [DecidableEq n] in
/-- The two-query implementation is the native Hermitian component product.
@isnad1 id=eq.0h4v.s10.50804ef9a579 from=translated src=- shape=4c975154 vocab=d5bb8ce2
-/
theorem run_hermitianPartProductProgram (A : Matrix n n ℂ) (imaginary : Bool) (x : n → ℂ) :
    (hermitianPartProductProgram imaginary x).run (matrixAdjointOracle A) =
      (if imaginary then (imaginaryPart A : Matrix n n ℂ) else (realPart A : Matrix n n ℂ)) *ᵥ x := by
  cases imaginary <;>
    simp only [hermitianPartProductProgram, QueryProgram.run, matrixAdjointOracle,
      Bool.false_eq_true, ↓reduceIte, realPart_apply_coe, imaginaryPart_apply_coe,
      Matrix.star_eq_conjTranspose, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec]
  all_goals
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
      RCLike.real_smul_eq_coe_mul]
    norm_num
    <;> ring

/-- Query count for one component recurrence.-/
def hermitianPartChebyshevCost : ℕ → ℕ
  | 0 => 0
  | k+1 => 2 + hermitianPartChebyshevCost k

/-- Exactly two primitive queries are used for each new polynomial degree.
@isnad1 id=eq.0h1v.s4.2348068f6127 from=translated src=- shape=ff508864 vocab=111be3ba
-/
theorem hermitianPartChebyshevCost_eq (M : ℕ) : hermitianPartChebyshevCost M = 2*M := by
  induction M with
  | zero => rfl
  | succ M ih => rw [hermitianPartChebyshevCost, ih]; omega

/-- Shared recurrence table, with unnormalized vectors and an oracle-free final
normalization. Previous columns are retained without additional queries.-/
def hermitianPartChebyshevProgram (imaginary : Bool) (b : n → ℂ) :
    (M : ℕ) → QueryProgram (Bool × (n → ℂ)) (n → ℂ) (ℕ → n → ℂ) (hermitianPartChebyshevCost M)
  | 0 => .pure (fun _ => b)
  | k+1 => (hermitianPartChebyshevProgram imaginary b k).bind fun V =>
      (hermitianPartProductProgram imaginary (V k)).map fun response =>
        Function.update V (k+1) (if k=0 then response else (2:ℂ) • response - V (k-1))

private theorem chebyshev_succ_mulVec (H : Matrix n n ℂ) (b : n → ℂ) (j : ℕ) :
    (aeval H (Chebyshev.T ℂ ((j+1:ℕ):ℤ))) *ᵥ b =
      if j=0 then H *ᵥ ((aeval H (Chebyshev.T ℂ (j:ℤ))) *ᵥ b)
      else (2:ℂ) • (H *ᵥ ((aeval H (Chebyshev.T ℂ (j:ℤ))) *ᵥ b)) -
        (aeval H (Chebyshev.T ℂ ((j-1:ℕ):ℤ))) *ᵥ b := by
  by_cases hj : j=0
  · subst j; simp
  rw [ite_eq_right hj, Nat.cast_add, Nat.cast_one, Chebyshev.T_add_one,
    map_sub, map_mul, map_mul, map_ofNat, aeval_X, Matrix.sub_mulVec]
  rw [show (j:ℤ)-1=((j-1:ℕ):ℤ) by omega]
  congr 1
  simp only [show (2 : Matrix n n ℂ) = (2:ℂ) • (1 : Matrix n n ℂ) by
    ext i l; simp [Matrix.ofNat_apply, Matrix.one_apply], Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_mulVec, Matrix.mulVec_mulVec]

/-- Every retained table entry is the actual polynomial vector for the native
real or imaginary Hermitian part, including the special degree-one step.
@isnad1 id=eq.1h6v.s10.f42f1ee3bb78 from=translated src=- shape=8d60ca0e vocab=1080abb2
-/
theorem run_hermitianPartChebyshevProgram (A : Matrix n n ℂ) (imaginary : Bool)
    (b : n → ℂ) (M j : ℕ) (hj : j ≤ M) :
    (hermitianPartChebyshevProgram imaginary b M).run (matrixAdjointOracle A) j =
      (aeval (if imaginary then (imaginaryPart A : Matrix n n ℂ) else (realPart A : Matrix n n ℂ))
        (Chebyshev.T ℂ (j:ℤ))) *ᵥ b := by
  induction M generalizing j with
  | zero =>
    have hj0 : j=0 := by omega
    subst j
    simp [hermitianPartChebyshevProgram, QueryProgram.run]
  | succ M ih =>
    rw [hermitianPartChebyshevProgram, QueryProgram.run_bind, QueryProgram.run_map,
      run_hermitianPartProductProgram]
    by_cases hlast : j=M+1
    · subst j
      rw [Function.update_self, chebyshev_succ_mulVec, ih M le_rfl, ih (M-1) (by omega)]
    · rw [Function.update_of_ne hlast]
      exact ih j (by omega)

/-- Normalizing the shared table computes every required polynomial column
without any more matrix or adjoint queries.-/
def hermitianPartChebyshevVectorProgram (imaginary : Bool) (b : n → ℂ) (M : ℕ) :
    QueryProgram (Bool × (n → ℂ)) (n → ℂ) (Matrix n (Fin (M+1)) ℂ)
      (hermitianPartChebyshevCost M) :=
  (hermitianPartChebyshevProgram imaginary b M).map fun V =>
    fun (r : n) (j : Fin (M+1)) => (normalizedChebyshevWeight j : ℂ) * V j.val r

/-- The actual component recurrence returns the exact native normalized columns.
@isnad1 id=eq.0h5v.s10.0b08906f94ab from=translated src=- shape=8a17d883 vocab=4f33ab60
-/
theorem run_hermitianPartChebyshevVectorProgram (A : Matrix n n ℂ) (imaginary : Bool)
    (b : n → ℂ) (M : ℕ) :
    (hermitianPartChebyshevVectorProgram imaginary b M).run (matrixAdjointOracle A) =
      normalizedChebyshevVectorMatrix
        (if imaginary then (imaginaryPart A : Matrix n n ℂ) else (realPart A : Matrix n n ℂ)) b M := by
  rw [hermitianPartChebyshevVectorProgram, QueryProgram.run_map]
  ext r j
  rw [normalizedChebyshevVectorMatrix_apply]
  rw [run_hermitianPartChebyshevProgram A imaginary b M j (by have := j.isLt; omega)]

/-- The two actual normalized vector families computed by `4M` primitive products.-/
def normalMixedVectorProgram (b : n → ℂ) (M : ℕ) :
    QueryProgram (Bool × (n → ℂ)) (n → ℂ)
      (Matrix n (Fin (M+1)) ℂ × Matrix n (Fin (M+1)) ℂ)
      (hermitianPartChebyshevCost M + hermitianPartChebyshevCost M) :=
  (hermitianPartChebyshevVectorProgram false b M).bind fun X =>
    (hermitianPartChebyshevVectorProgram true b M).map fun Y => (X,Y)

/-- Exact realization of both normalized vector matrices by the charged two-sided oracle.
atlas: normal-matrix-mixed-chebyshev-moments (partial)
@isnad1 id=eq.0h4v.s10.86a88729ba5a from=translated src=- shape=18be65ec vocab=a394ca2a
-/
theorem run_normalMixedVectorProgram (A : Matrix n n ℂ) (b : n → ℂ) (M : ℕ) :
    (normalMixedVectorProgram b M).run (matrixAdjointOracle A) =
      (normalizedChebyshevVectorMatrix (realPart A : Matrix n n ℂ) b M,
        normalizedChebyshevVectorMatrix (imaginaryPart A : Matrix n n ℂ) b M) := by
  simp only [normalMixedVectorProgram, QueryProgram.run_bind, QueryProgram.run_map,
    run_hermitianPartChebyshevVectorProgram, Bool.false_eq_true, ↓reduceIte]

/-- Compute the complete cross-Gram matrix by oracle-free finite scalar operations.-/
def normalMixedMomentProgram (b : n → ℂ) (M : ℕ) :
    QueryProgram (Bool × (n → ℂ)) (n → ℂ) (Matrix (Fin (M+1)) (Fin (M+1)) ℂ)
      (hermitianPartChebyshevCost M + hermitianPartChebyshevCost M) :=
  (normalMixedVectorProgram b M).map fun XY => XY.1ᴴ * XY.2

omit [Fintype n] [DecidableEq n] in
/-- Each actual component coordinate is evaluated by its counted scalar program,
for an arbitrary oracle, before any normal-matrix hypothesis is imposed.
@isnad1 id=eq.0h5v.s6.623cefe28e62 from=translated src=- shape=1975267e vocab=1e2454ed
-/
theorem run_hermitianPartProductProgram_eq_scalar
    (oracle : Bool × (n → ℂ) → n → ℂ) (imaginary : Bool) (x : n → ℂ) (r : n) :
    ((hermitianPartProductProgram imaginary x).run oracle) r =
      (hermitianPartScalarProgram imaginary (oracle (false,x) r) (oracle (true,x) r)).run := by
  cases imaginary <;> rfl

omit [Fintype n] [DecidableEq n] in
/-- The actual next retained coordinate is exactly the counted recurrence update.
@isnad1 id=other.0h6v.s7.942222658a1e from=translated src=- shape=44ba89b5 vocab=a53b8202
-/
theorem run_hermitianPartChebyshevProgram_succ_eq_scalar
    (oracle : Bool × (n → ℂ) → n → ℂ) (imaginary : Bool) (b : n → ℂ) (k : ℕ) (r : n) :
    let V := (hermitianPartChebyshevProgram imaginary b k).run oracle
    let response := (hermitianPartProductProgram imaginary (V k)).run oracle
    ((hermitianPartChebyshevProgram imaginary b (k+1)).run oracle) (k+1) r =
      (chebyshevStepScalarProgram k (response r) (V (k-1) r)).run := by
  dsimp only
  rw [hermitianPartChebyshevProgram, QueryProgram.run_bind, QueryProgram.run_map,
    Function.update_self, run_chebyshevStepScalarProgram]
  by_cases hk : k=0 <;> simp [hk, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

omit [Fintype n] [DecidableEq n] in
/-- Every actual normalized readout has the one-multiplication scalar realization.
@isnad1 id=eq.0h7v.s7.b73417d874c2 from=translated src=- shape=f9bb790f vocab=663f3725
-/
theorem run_hermitianPartChebyshevVectorProgram_eq_scalar
    (oracle : Bool × (n → ℂ) → n → ℂ) (imaginary : Bool) (b : n → ℂ)
    (M : ℕ) (r : n) (j : Fin (M+1)) :
    ((hermitianPartChebyshevVectorProgram imaginary b M).run oracle) r j =
      (chebyshevNormalizeScalarProgram j
        (((hermitianPartChebyshevProgram imaginary b M).run oracle) j r)).run := by
  rw [hermitianPartChebyshevVectorProgram, QueryProgram.run_map]
  rfl

omit [DecidableEq n] in
/-- Every output entry uses the actual finite scalar cross-Gram computation.
@isnad1 id=other.0h6v.s8.75eb617d8c09 from=translated src=- shape=ca2fe104 vocab=2fe09b5e
-/
theorem run_normalMixedMomentProgram_eq_scalar
    (oracle : Bool × (n → ℂ) → n → ℂ) (b : n → ℂ) (M : ℕ) (j k : Fin (M+1)) :
    let XY := (normalMixedVectorProgram b M).run oracle
    ((normalMixedMomentProgram b M).run oracle) j k =
      (crossGramScalarProgram XY.1 XY.2 j k).run := by
  dsimp only
  rw [normalMixedMomentProgram, QueryProgram.run_map]
  exact (run_crossGramScalarProgram _ _ j k).symm

/-- Scalar work evaluated on the actual response histories and retained tables
of the native query strategy. The preceding local bridges identify every
counted scalar expression with the corresponding actual program operation.-/
def normalMixedProgramScalarWork (b : n → ℂ) (M : ℕ)
    (oracle : Bool × (n → ℂ) → n → ℂ) : ℕ :=
  let V := fun imaginary k => (hermitianPartChebyshevProgram imaginary b k).run oracle
  let XY := (normalMixedVectorProgram b M).run oracle
  normalMixedScalarWork M
    (fun imaginary k => oracle (false,V imaginary k k))
    (fun imaginary k => oracle (true,V imaginary k k))
    (fun imaginary k => V imaginary k (k-1)) XY.1 XY.2

omit [DecidableEq n] in
/-- The actual native query strategy has the stated additional scalar work for
every oracle, including degree zero. Fixed normalized coefficients are inputs.
atlas: normal-matrix-mixed-chebyshev-moments (partial)
@isnad1 id=le.0h4v.s6.833d8078b892 from=translated src=- shape=5131cd9c vocab=a9605abb
-/
theorem normalMixedProgramScalarWork_le (b : n → ℂ) (M : ℕ)
    (oracle : Bool × (n → ℂ) → n → ℂ) :
    normalMixedProgramScalarWork b M oracle ≤ 13*Fintype.card n*(M+1)^2 := by
  unfold normalMixedProgramScalarWork
  exact (normalMixedScalarWork_le_budget _ _ _ _ _ _).trans (normalMixedArithmeticBudget_le _ _)

/-- Native normalized polynomial cross-Gram output, with no additional queries.
@isnad1 id=eq.0h4v.s10.0fb11a84ea2b from=translated src=- shape=2e09a5dd vocab=89b7c7d1
-/
theorem run_normalMixedMomentProgram (A : Matrix n n ℂ) (b : n → ℂ) (M : ℕ) :
    (normalMixedMomentProgram b M).run (matrixAdjointOracle A) =
      (normalizedChebyshevVectorMatrix (realPart A : Matrix n n ℂ) b M)ᴴ *
        normalizedChebyshevVectorMatrix (imaginaryPart A : Matrix n n ℂ) b M := by
  rw [normalMixedMomentProgram, QueryProgram.run_map, run_normalMixedVectorProgram]

/-- The budget of the native two-sided recurrence is exactly `4M`, including `M=0`.
atlas: normal-matrix-mixed-chebyshev-moments (partial)
@isnad1 id=eq.0h1v.s4.49ddb7be9d5b from=translated src=- shape=08a9c1e8 vocab=de1b075c
-/
theorem normalMixedMomentProgram_queryCount (M : ℕ) :
    hermitianPartChebyshevCost M + hermitianPartChebyshevCost M = 4*M := by
  rw [hermitianPartChebyshevCost_eq]
  omega

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
