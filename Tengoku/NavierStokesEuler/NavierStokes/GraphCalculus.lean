import Tengoku.Seed.Analysis.Calculus.Deriv.Comp
import Tengoku.Seed.Analysis.Calculus.Deriv.Prod
import Tengoku.Seed.Analysis.Calculus.FDeriv.Symmetric
import Tengoku.Seed.Analysis.SpecialFunctions.Pow.Deriv

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Exact differential calculus on the auxiliary graph

The physical variables are `(r,t)` and the auxiliary variable is in `ℝ²`.
The graph is `Y(r,t) = r^d • vr + t • vt`, as in Definition 8.1 of the
candidate manuscript. The radial formulas below are stated away from `r = 0`.
All differential operators use Mathlib's actual Fréchet derivatives.
-/

noncomputable section

namespace NavierStokes.GraphCalculus

abbrev Plane := ℝ × ℝ
abbrev Lift := Plane × Plane

/-- The radial coefficient in the exact graph derivative.-/
def radialSpeed (d r : ℝ) : ℝ := d * r ^ (d - 1)

/-- Embed physical radial/time coordinates in the auxiliary lift.-/
def graph (d : ℝ) (vr vt : Plane) (q : Plane) : Lift :=
  (q, q.1 ^ d • vr + q.2 • vt)

def pullback (d : ℝ) (vr vt : Plane) (F : Lift → ℝ) : Plane → ℝ :=
  fun q => F (graph d vr vt q)

def radialVector (d : ℝ) (vr : Plane) (p : Lift) : Lift :=
  ((1, 0), radialSpeed d p.1.1 • vr)

def timeVector (vt : Plane) : Lift := ((0, 1), vt)

/-- Differentiation along a vector field, defined by the genuine derivative.-/
def along (V : Lift → Lift) (F : Lift → ℝ) (p : Lift) : ℝ :=
  fderiv ℝ F p (V p)

def radialOp (d : ℝ) (vr : Plane) (F : Lift → ℝ) : Lift → ℝ :=
  along (radialVector d vr) F

def timeOp (vt : Plane) (F : Lift → ℝ) : Lift → ℝ :=
  along (fun _ => timeVector vt) F

def partialR (u : Plane → ℝ) (q : Plane) : ℝ :=
  deriv (fun r => u (r, q.2)) q.1

def partialT (u : Plane → ℝ) (q : Plane) : ℝ :=
  deriv (fun t => u (q.1, t)) q.2

/-- A general commutator identity when both cross derivatives of the vector
fields vanish. The regularity assumption is ordinary `C²` regularity.
@isnad1 id=eq.5h4v.s11.1ba1160a02e8 from=translated src=- shape=4fc51dc0 vocab=1e288bb9
-/
theorem along_comm_of_cross_zero (F : Lift → ℝ) (V W : Lift → Lift) (p : Lift)
    (hF : ContDiffAt ℝ 2 F p)
    (hV : DifferentiableAt ℝ V p) (hW : DifferentiableAt ℝ W p)
    (hVW : fderiv ℝ V p (W p) = 0)
    (hWV : fderiv ℝ W p (V p) = 0) :
    along V (along W F) p = along W (along V F) p := by
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold along
  rw [fderiv_clm_apply hDF hW, fderiv_clm_apply hDF hV]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, hVW, hWV, map_zero, zero_add]
  exact (hF.isSymmSndFDerivAt (by simp)).eq (V p) (W p)

/-- Exact derivative of the graph along a radial coordinate line.
@isnad1 id=hasderiv.1h5v.s7.ace27a6b8ae5 from=translated src=- shape=15300671 vocab=92c6a806
-/
theorem hasDerivAt_graph_radial (d : ℝ) (vr vt : Plane) (r t : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun s => graph d vr vt (s, t))
      (radialVector d vr (graph d vr vt (r, t))) r := by
  have hp := (Real.hasDerivAt_rpow_const (p := d) (Or.inl hr)).smul_const vr
  have hb := hp.add (hasDerivAt_const r (t • vt))
  have hq := (hasDerivAt_id r).prodMk (hasDerivAt_const r t)
  simpa [graph, radialVector, radialSpeed] using hq.prodMk hb

/-- The time direction has constant graph velocity.
@isnad1 id=hasderiv.0h5v.s7.dbfcaba4dccb from=translated src=- shape=98865ebd vocab=84041999
-/
theorem hasDerivAt_graph_time (d : ℝ) (vr vt : Plane) (r t : ℝ) :
    HasDerivAt (fun s => graph d vr vt (r, s)) (timeVector vt) t := by
  have hb := (hasDerivAt_const t (r ^ d • vr)).add ((hasDerivAt_id t).smul_const vt)
  have hq := (hasDerivAt_const t r).prodMk (hasDerivAt_id t)
  simpa [graph, timeVector] using hq.prodMk hb

/-- First radial derivative of the physical pullback equals the exact graph operator.
@isnad1 id=eq.2h5v.s7.37c7fac3f2d2 from=translated src=- shape=d7498f4e vocab=7be560f2
-/
theorem partialR_pullback (d : ℝ) (vr vt : Plane) (F : Lift → ℝ) (q : Plane)
    (hr : q.1 ≠ 0) (hF : DifferentiableAt ℝ F (graph d vr vt q)) :
    partialR (pullback d vr vt F) q = radialOp d vr F (graph d vr vt q) := by
  exact (hF.hasFDerivAt.comp_hasDerivAt q.1
    (hasDerivAt_graph_radial d vr vt q.1 q.2 hr)).deriv

/-- First time derivative of the physical pullback equals the exact graph operator.
@isnad1 id=eq.1h5v.s7.2420adbe39ef from=translated src=- shape=0ec7835e vocab=9eba9ede
-/
theorem partialT_pullback (d : ℝ) (vr vt : Plane) (F : Lift → ℝ) (q : Plane)
    (hF : DifferentiableAt ℝ F (graph d vr vt q)) :
    partialT (pullback d vr vt F) q = timeOp vt F (graph d vr vt q) := by
  exact (hF.hasFDerivAt.comp_hasDerivAt q.2
    (hasDerivAt_graph_time d vr vt q.1 q.2)).deriv

/-- The coordinate map is smooth to every order away from the axis.
@isnad1 id=contdiff.1h5v.s7.22b08fc3198e from=translated src=- shape=89b0744c vocab=054185ef
-/
theorem contDiffAt_graph {n : WithTop ℕ∞} (d : ℝ) (vr vt : Plane) (q : Plane)
    (hr : q.1 ≠ 0) : ContDiffAt ℝ n (graph d vr vt) q := by
  unfold graph
  exact contDiffAt_id.prodMk
    (((contDiffAt_fst.rpow_const_of_ne hr).smul contDiffAt_const).add
      (contDiffAt_snd.smul contDiffAt_const))

private def radiusProjection : Lift →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane Plane)

/-- This form keeps the exponent arithmetic of the derivative explicit.-/
def radialAcceleration (d r : ℝ) : ℝ :=
  d * ((d - 1) * r ^ (d - 1 - 1))

private theorem hasFDerivAt_radialVector (d : ℝ) (vr : Plane) (p : Lift)
    (hr : p.1.1 ≠ 0) :
    HasFDerivAt (radialVector d vr)
      ((0 : Lift →L[ℝ] Plane).prod
        (((radialAcceleration d p.1.1) • radiusProjection).smulRight vr)) p := by
  have hrad : HasFDerivAt (fun z : Lift => z.1.1) radiusProjection p :=
    radiusProjection.hasFDerivAt
  have hpow := hrad.rpow_const (p := d - 1) (Or.inl hr)
  have hs : HasFDerivAt (fun z : Lift => radialSpeed d z.1.1)
      (radialAcceleration d p.1.1 • radiusProjection) p := by
    simpa only [radialSpeed, radialAcceleration, Pi.smul_apply, smul_eq_mul, smul_smul] using
      hpow.fun_const_smul d
  exact (hasFDerivAt_const (1, 0) p).prodMk (hs.smul_const vr)

/--
@isnad1 id=differen.1h3v.s8.db5cc2f43739 from=translated src=- shape=be8a3894 vocab=1a18a8c2
-/
theorem differentiableAt_radialVector (d : ℝ) (vr : Plane) (p : Lift)
    (hr : p.1.1 ≠ 0) : DifferentiableAt ℝ (radialVector d vr) p :=
  (hasFDerivAt_radialVector d vr p hr).differentiableAt

/-- The radial graph coefficient is independent of both time and the
auxiliary coordinates. Its derivative in the time graph direction is zero.
@isnad1 id=eq.1h4v.s10.2fc413eba5f2 from=translated src=- shape=d1d5751a vocab=fed755a4
-/
theorem fderiv_radialVector_timeVector (d : ℝ) (vr vt : Plane) (p : Lift)
    (hr : p.1.1 ≠ 0) :
    fderiv ℝ (radialVector d vr) p (timeVector vt) = 0 := by
  rw [(hasFDerivAt_radialVector d vr p hr).fderiv]
  simp [radiusProjection, timeVector]

/-- The actual radial and time graph operators commute on every `C²` lift,
away from the radial axis. This proves the relevant assertion of §8.1.
@isnad1 id=eq.2h5v.s7.200e4e2b8ead from=translated src=- shape=18889ae5 vocab=5ce4752f
-/
theorem radialOp_timeOp_comm (d : ℝ) (vr vt : Plane) (F : Lift → ℝ) (p : Lift)
    (hr : p.1.1 ≠ 0) (hF : ContDiffAt ℝ 2 F p) :
    radialOp d vr (timeOp vt F) p = timeOp vt (radialOp d vr F) p := by
  apply along_comm_of_cross_zero F (radialVector d vr) (fun _ => timeVector vt) p hF
    (differentiableAt_radialVector d vr p hr) (differentiableAt_const _)
  · exact fderiv_radialVector_timeVector d vr vt p hr
  · simp

/--
@isnad1 id=differen.1h3v.s8.75ef5196797d from=translated src=- shape=21986f8a vocab=9069027d
-/
theorem differentiableAt_timeOp (vt : Plane) (F : Lift → ℝ) (p : Lift)
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (timeOp vt F) p := by
  exact ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const (timeVector vt))

/--
@isnad1 id=differen.2h4v.s8.62e095ad82f2 from=translated src=- shape=af2470ac vocab=5336e99c
-/
theorem differentiableAt_radialOp (d : ℝ) (vr : Plane) (F : Lift → ℝ) (p : Lift)
    (hr : p.1.1 ≠ 0) (hF : ContDiffAt ℝ 2 F p) :
    DifferentiableAt ℝ (radialOp d vr F) p := by
  exact ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_radialVector d vr p hr)

/-- Restriction to the graph preserves each differentiability order away
from the axis, in particular `C∞` when the order is `∞`.
@isnad1 id=contdiff.2h6v.s7.474f7b3cfda6 from=translated src=- shape=7215f6ef vocab=a1a7785a
-/
theorem contDiffAt_pullback {n : WithTop ℕ∞} (d : ℝ) (vr vt : Plane)
    (F : Lift → ℝ) (q : Plane) (hr : q.1 ≠ 0)
    (hF : ContDiffAt ℝ n F (graph d vr vt q)) :
    ContDiffAt ℝ n (pullback d vr vt F) q :=
  hF.comp q (contDiffAt_graph d vr vt q hr)

/-- Differentiate the restricted time derivative in the radial direction.
@isnad1 id=eq.2h5v.s7.55e2d05eff82 from=translated src=- shape=d0a25e20 vocab=b334ecfd
-/
theorem partialR_partialT_pullback (d : ℝ) (vr vt : Plane) (F : Lift → ℝ)
    (q : Plane) (hr : q.1 ≠ 0) (hF : ContDiff ℝ 2 F) :
    partialR (partialT (pullback d vr vt F)) q =
      radialOp d vr (timeOp vt F) (graph d vr vt q) := by
  have ht : partialT (pullback d vr vt F) = pullback d vr vt (timeOp vt F) := by
    funext z
    exact partialT_pullback d vr vt F z (hF.differentiable (by norm_num) _)
  rw [ht]
  exact partialR_pullback d vr vt (timeOp vt F) q hr
    (differentiableAt_timeOp vt F _ hF.contDiffAt)

/-- Differentiate the restricted radial derivative in the time direction.
@isnad1 id=eq.2h5v.s7.3351fa69a691 from=translated src=- shape=04fcb344 vocab=b334ecfd
-/
theorem partialT_partialR_pullback (d : ℝ) (vr vt : Plane) (F : Lift → ℝ)
    (q : Plane) (hr : q.1 ≠ 0) (hF : ContDiff ℝ 2 F) :
    partialT (partialR (pullback d vr vt F)) q =
      timeOp vt (radialOp d vr F) (graph d vr vt q) := by
  have hrline :
      (fun t => partialR (pullback d vr vt F) (q.1, t)) =
        (fun t => pullback d vr vt (radialOp d vr F) (q.1, t)) := by
    funext t
    exact partialR_pullback d vr vt F (q.1, t) hr
      (hF.differentiable (by norm_num) _)
  unfold partialT
  rw [hrline]
  exact partialT_pullback d vr vt (radialOp d vr F) q
    (differentiableAt_radialOp d vr F _ hr hF.contDiffAt)

/-- The mixed physical derivatives commute, and both orders coincide with
the corresponding iterated exact graph operators.
@isnad1 id=eq.2h5v.s7.8acf4d037d9d from=translated src=- shape=b8379bd4 vocab=4637fe74
-/
theorem mixed_partial_pullback_comm (d : ℝ) (vr vt : Plane) (F : Lift → ℝ)
    (q : Plane) (hr : q.1 ≠ 0) (hF : ContDiff ℝ 2 F) :
    partialR (partialT (pullback d vr vt F)) q =
      partialT (partialR (pullback d vr vt F)) q := by
  rw [partialR_partialT_pullback d vr vt F q hr hF,
    partialT_partialR_pullback d vr vt F q hr hF]
  exact radialOp_timeOp_comm d vr vt F _ hr hF.contDiffAt

/-- A derivative in an auxiliary direction is the ordinary dot product
with the two auxiliary partial derivatives.
@isnad1 id=eq.0h3v.s11.6f886c9661b6 from=translated src=- shape=f1cbd195 vocab=94b67338
-/
theorem auxiliary_directional_eq (F : Lift → ℝ) (p : Lift) (v : Plane) :
    fderiv ℝ F p ((0, 0), v) =
      v.1 * fderiv ℝ F p ((0, 0), (1, 0)) +
        v.2 * fderiv ℝ F p ((0, 0), (0, 1)) := by
  have hv : ((0, 0), v) =
      v.1 • (((0, 0), (1, 0)) : Lift) + v.2 • (((0, 0), (0, 1)) : Lift) := by
    ext <;> simp
  rw [hv, map_add, map_smul, map_smul]
  rfl

/-- This is exactly `∂r + d r^(d-1) (vr · ∂Y)`.
@isnad1 id=eq.0h4v.s11.056806ebaf18 from=translated src=- shape=fdafffa6 vocab=4058c882
-/
theorem radialOp_expanded (d : ℝ) (vr : Plane) (F : Lift → ℝ) (p : Lift) :
    radialOp d vr F p = fderiv ℝ F p ((1, 0), (0, 0)) +
      radialSpeed d p.1.1 *
        (vr.1 * fderiv ℝ F p ((0, 0), (1, 0)) +
          vr.2 * fderiv ℝ F p ((0, 0), (0, 1))) := by
  change fderiv ℝ F p (radialVector d vr p) = _
  have hv : radialVector d vr p =
      (((1, 0), (0, 0)) : Lift) + radialSpeed d p.1.1 • (((0, 0), vr) : Lift) := by
    ext <;> simp [radialVector]
  rw [hv, map_add, map_smul, auxiliary_directional_eq]
  rfl

/-- This is exactly `∂t + vt · ∂Y`.
@isnad1 id=eq.0h3v.s11.cda877633269 from=translated src=- shape=8b791e1a vocab=f637e4c2
-/
theorem timeOp_expanded (vt : Plane) (F : Lift → ℝ) (p : Lift) :
    timeOp vt F p = fderiv ℝ F p ((0, 1), (0, 0)) +
      (vt.1 * fderiv ℝ F p ((0, 0), (1, 0)) +
        vt.2 * fderiv ℝ F p ((0, 0), (0, 1))) := by
  change fderiv ℝ F p (timeVector vt) = _
  have hv : timeVector vt =
      (((0, 1), (0, 0)) : Lift) + (((0, 0), vt) : Lift) := by
    ext <;> simp [timeVector]
  rw [hv, map_add, auxiliary_directional_eq]

end NavierStokes.GraphCalculus
