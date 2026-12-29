import Tengoku.QrcpBoundedCoherence.QRCPProof.Definitions

/-! Tengoku change notice: this file was changed by the Tengoku factory from https://github.com/frenzymath/qrcp-bounded-coherence-obstruction@9a6a1fb96d97, `QRCPProof/Construction.lean`: removed 2 `#adaptation_note` / `set_option linter` line(s) (notes and linter settings: no declaration depends on them). What every declaration states is unchanged, and every proof is checked again by the kernel and by the tree's own build. -/

/-! # Construction of the QRCP counterexample matrix

This file formalizes the matrix construction from the informal blueprint
`informal/02_construction.md`.

The construction builds a matrix A ∈ ℝ^{k×n} (with k = m+1 rows) whose columns
are partitioned into several blocks:
- m selected columns `a_{p_q}`
- 1 final selected column `a_p`
- 2 cross labels `a_{c_i}`
- H pure frame columns
- J residual-only columns

The transpose Q = A^T ∈ ℝ^{n×k} has orthonormal columns (proven in Lemma 2).

## Naming conventions

- `k = m + 1` is the number of rows of A (number of columns of Q)
- `n` is the total number of columns of A (number of rows of Q)
- `ColIndex` is the inductive type indexing all columns of A
- `GlobalParams` bundles all global construction parameters
- `Decomposition` bundles the M_rem = Σ_h W_h u_h u_h^T decomposition
- `ResidualParams` bundles parameters for residual-only labels
-/


-- ---------------------------------------------------------------------------
-- Helper lemmas
-- ---------------------------------------------------------------------------
namespace Tengoku.QrcpBoundedCoherence end Tengoku.QrcpBoundedCoherence open Tengoku.QrcpBoundedCoherence
/--
@isnad1 id=lt.1h1v.s4.79e80dc3617f from=translated src=- shape=a4e70fc9 vocab=1ae6d130
-/
lemma Nat.sub_one_lt_of_pos {n : ℕ} (hn : n > 0) : n - 1 < n := by
  cases n with
  | zero => linarith
  | succ n => simp

-- ---------------------------------------------------------------------------
-- Column index type
-- ---------------------------------------------------------------------------

/-- Index type for all columns of the matrix A.

The columns are, in order:
- `selected q` for q = 0, ..., m-1: the m selected columns a_{p_q}
- `finalSelected`: the final selected column a_p
- `cross i` for i = 0, 1: the two cross labels a_{c_i}
- `frame h` for h = 0, ..., H-1: pure upper-left frame columns
- `residual j` for j = 0, ..., J-1: the residual-only columns-/
inductive _root_.Tengoku.QrcpBoundedCoherence.ColIndex (m H J : ℕ)
  | selected (q : Fin m)
  | finalSelected
  | cross (i : Fin 2)
  | frame (h : Fin H)
  | residual (j : Fin J)

deriving Fintype, DecidableEq

-- ---------------------------------------------------------------------------
-- Global construction parameters
-- ---------------------------------------------------------------------------

/-- Bundle of global construction parameters.

All parameters are chosen to satisfy the constraints in the blueprint:
- H_star > 1, B > 0, e ≥ 0, K ≥ 1 are given
- eta > 0 satisfies exp(2*eta) < H_star
- m is a large positive integer with k = m+1 ≥ K
- alpha > 0 is a small scale
- sigma_t ∈ {+1, -1} are signs-/
structure _root_.Tengoku.QrcpBoundedCoherence.GlobalParams where
  H_star : ℝ
  hH_star : H_star > 1
  B : ℝ
  hB : B > 0
  e : ℝ
  he : e ≥ 0
  K : ℕ
  hK : K ≥ 1
  eta : ℝ
  heta_pos : eta > 0
  heta_bound : Real.exp (2 * eta) < H_star
  m : ℕ
  hm : m > 0
  hk : m + 1 ≥ K
  alpha : ℝ
  halpha : alpha > 0
  sigma : Fin m → ℝ
  hsigma : ∀ t, sigma t = 1 ∨ sigma t = -1

namespace Tengoku.QrcpBoundedCoherence.GlobalParams

-- ---------------------------------------------------------------------------
-- Derived quantities
-- ---------------------------------------------------------------------------

/-- Epsilon parameter: ε = exp(-η/k) where k = m + 1-/
noncomputable def epsilon (p : GlobalParams) : ℝ :=
  Real.exp (-p.eta / (p.m + 1))

/-- Decreasing scales: d_t = α * ε^(t-1) for 1 ≤ t ≤ m.

In 0-indexed notation: d_t = α * ε^t for t = 0, ..., m-1.-/
noncomputable def d (p : GlobalParams) (t : Fin p.m) : ℝ :=
  p.alpha * p.epsilon ^ t.1

/-- s = sqrt(1 - ε^2)-/
noncomputable def s (p : GlobalParams) : ℝ :=
  Real.sqrt (1 - p.epsilon ^ 2)

/-- d_m = d at the last index (t = m-1)-/
noncomputable def d_m (p : GlobalParams) : ℝ :=
  p.d ⟨p.m - 1, Nat.sub_one_lt_of_pos p.hm⟩

/-- r = τ_0 * d_m^2, the squared residual score of the final selected column-/
noncomputable def r (p : GlobalParams) : ℝ :=
  let tau_0 := 1 / 16
  tau_0 * p.d_m ^ 2

-- ---------------------------------------------------------------------------
-- Constants
-- ---------------------------------------------------------------------------

/-- beta = 1/2-/
noncomputable def beta : ℝ := 1 / 2
/-- gamma_0 = 1/4-/
noncomputable def gamma_0 : ℝ := 1 / 4
/-- tau_0 = 1/16-/
noncomputable def tau_0 : ℝ := 1 / 16
/-- delta_res = 1/2-/
noncomputable def delta_res : ℝ := 1 / 2

-- ---------------------------------------------------------------------------
-- Selected columns
-- ---------------------------------------------------------------------------

/-- Upper-triangular matrix R_beta ∈ ℝ^{m×m}:
- (R_beta)_{t,t} = d_t
- (R_beta)_{t,q} = -beta * sigma_t * sigma_q * s * d_t  for t < q
- (R_beta)_{t,q} = 0                                   for t > q-/
noncomputable def R_beta (p : GlobalParams) : Matrix (Fin p.m) (Fin p.m) ℝ :=
  fun t q =>
    if t = q then p.d t
    else if t.1 < q.1 then
      -beta * p.sigma t * p.sigma q * p.s * p.d t
    else 0

/-- Vector z ∈ ℝ^m, the first m entries of the final selected column.

z_t = gamma_0 * sigma_t * s * d_t           for 1 ≤ t < m (0-indexed: t < m-1)
z_m = gamma_0 * sigma_m * sqrt(1 - tau_0) * d_m  (0-indexed: t = m-1)-/
noncomputable def z (p : GlobalParams) : Fin p.m → ℝ :=
  fun t =>
    if t.1 < p.m - 1 then
      gamma_0 * p.sigma t * p.s * p.d t
    else
      gamma_0 * p.sigma t * Real.sqrt (1 - tau_0) * p.d t

/-- eta_p = sqrt(τ_0) * d_m, the last entry of the final selected column-/
noncomputable def eta_p (p : GlobalParams) : ℝ :=
  Real.sqrt tau_0 * p.d_m

-- ---------------------------------------------------------------------------
-- Cross labels
-- ---------------------------------------------------------------------------

/-- kappa_z = 1 + a_1^2 + a_2^2 = 1 + (3/5)^2 + (4/5)^2-/
noncomputable def kappa_z : ℝ := 1 + (3 / 5) ^ 2 + (4 / 5) ^ 2

/-- kappa_eta = 1 + b_1^2 + b_2^2 = 1 + (7/15)^2 + (9/10)^2-/
noncomputable def kappa_eta : ℝ := 1 + (7 / 15) ^ 2 + (9 / 10) ^ 2

-- ---------------------------------------------------------------------------
-- Remaining first-block covariance
-- ---------------------------------------------------------------------------

/-- Remaining first-block covariance:
M_rem = I_m - R_beta * R_beta^T - kappa_z * z * z^T-/
noncomputable def M_rem (p : GlobalParams) : Matrix (Fin p.m) (Fin p.m) ℝ :=
  (1 : Matrix (Fin p.m) (Fin p.m) ℝ) - p.R_beta * p.R_beta.transpose
    - kappa_z • Matrix.vecMulVec p.z p.z

-- ---------------------------------------------------------------------------
-- Column vectors (as functions Fin (m+1) → ℝ)
-- ---------------------------------------------------------------------------

/-- Selected column a_{p_q} = (R_beta(:,q), 0) ∈ ℝ^{m+1}-/
noncomputable def a_pq (p : GlobalParams) (q : Fin p.m) : Fin (p.m + 1) → ℝ :=
  fun i =>
    if h : i.1 < p.m then p.R_beta (Fin.castLT i h) q
    else 0

/-- Final selected column a_p = (z, eta_p) ∈ ℝ^{m+1}-/
noncomputable def a_p (p : GlobalParams) : Fin (p.m + 1) → ℝ :=
  fun i =>
    if h : i.1 < p.m then p.z (Fin.castLT i h)
    else p.eta_p

/-- Cross label a_{c_i} = (a_i * z, -b_i * eta_p) ∈ ℝ^{m+1}
where a_1 = 3/5, a_2 = 4/5, b_1 = 7/15, b_2 = 9/10-/
noncomputable def a_cross (p : GlobalParams) (idx : Fin 2) : Fin (p.m + 1) → ℝ :=
  let a := ![3 / 5, 4 / 5]
  let b := ![7 / 15, 9 / 10]
  fun i =>
    if h : i.1 < p.m then a idx * p.z (Fin.castLT i h)
    else -b idx * p.eta_p

-- ---------------------------------------------------------------------------
-- Selected block R_+
-- ---------------------------------------------------------------------------

/-- Selected block R_+ = [R_beta  z; 0  eta_p] ∈ ℝ^{(m+1)×(m+1)}

The selected matrix M(Q) will be R_+^T.-/
noncomputable def R_plus (p : GlobalParams) :
    Matrix (Fin (p.m + 1)) (Fin (p.m + 1)) ℝ :=
  fun i j =>
    if h_i : i.1 < p.m then
      if h_j : j.1 < p.m then
        p.R_beta (Fin.castLT i h_i) (Fin.castLT j h_j)
      else
        p.z (Fin.castLT i h_i)
    else
      if _ : j.1 < p.m then 0
      else p.eta_p

end Tengoku.QrcpBoundedCoherence.GlobalParams

-- ---------------------------------------------------------------------------
-- Decomposition of M_rem
-- ---------------------------------------------------------------------------

/-- Decomposition of M_rem into finitely many rank-one atoms:
M_rem = Σ_h W_h * u_h * u_h^T

with unit vectors u_h and positive weights W_h < r/2.

This decomposition is taken as a hypothesis/parameter since its existence
(for sufficiently small alpha and large m) is proven separately.-/
structure _root_.Tengoku.QrcpBoundedCoherence.Decomposition (p : GlobalParams) where
  H : ℕ
  W : Fin H → ℝ
  u : Fin H → (Fin p.m → ℝ)
  hW_pos : ∀ h, W h > 0
  hunit : ∀ h, ∑ i : Fin p.m, u h i ^ 2 = 1
  hdecomp : ∀ i j : Fin p.m,
    p.M_rem i j = ∑ h : Fin H, W h * u h i * u h j
  hW_bound : ∀ h, W h < p.d_m ^ 2

-- ---------------------------------------------------------------------------
-- Residual-only label parameters
-- ---------------------------------------------------------------------------

/-- Parameters for residual-only labels.

mu_res = 1 - kappa_eta * r > 0

Split into finitely many positive numbers theta_j < r/2.-/
structure _root_.Tengoku.QrcpBoundedCoherence.ResidualParams (p : GlobalParams) (d : Decomposition p) where
  J : ℕ
  theta : Fin J → ℝ
  htheta_pos : ∀ j, theta j > 0
  htheta_lt_cres : ∀ j, theta j < p.r / 2
  hmu_res_pos : 1 - GlobalParams.kappa_eta * p.r > 0
  hsum_theta : ∑ j : Fin J, theta j = 1 - GlobalParams.kappa_eta * p.r

-- ---------------------------------------------------------------------------
-- Full matrix A and Q = A^T
-- ---------------------------------------------------------------------------

open Tengoku.QrcpBoundedCoherence.GlobalParams

/-- Full matrix A ∈ ℝ^{(m+1) × n} with all columns.

The columns are:
- selected columns a_{p_q} for q = 0, ..., m-1
- final selected column a_p
- cross labels a_{c_i} for i = 0, 1
- pure frame columns f_h = (√W_h · u_h, 0) for h = 0, ..., H-1
- residual-only columns a_{res,j} for j = 0, ..., J-1-/
noncomputable def _root_.Tengoku.QrcpBoundedCoherence.A (p : GlobalParams)
    (d : Decomposition p)
    (rp : ResidualParams p d)
    : Matrix (Fin (p.m + 1)) (ColIndex p.m d.H rp.J) ℝ :=
  fun i idx => match idx with
    | ColIndex.selected q =>
        p.a_pq q i
    | ColIndex.finalSelected =>
        p.a_p i
    | ColIndex.cross idx =>
        p.a_cross idx i
    | ColIndex.frame h =>
        if h' : i.1 < p.m then
          Real.sqrt (d.W h) * d.u h (Fin.castLT i h')
        else 0
    | ColIndex.residual j =>
        if _ : i.1 < p.m then 0
        else Real.sqrt (rp.theta j)

/-- Q = A^T-/
noncomputable def _root_.Tengoku.QrcpBoundedCoherence.Q (p : GlobalParams)
    (d : Decomposition p)
    (rp : ResidualParams p d)
    : Matrix (ColIndex p.m d.H rp.J) (Fin (p.m + 1)) ℝ :=
  (A p d rp).transpose
-- Tengoku: root names of this library moved to Tengoku.QrcpBoundedCoherence so they do not collide with other libraries (generated)
