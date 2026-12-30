import Tengoku.NavierStokesEuler.NavierStokes.SimilarityCoordinates
import Tengoku.NavierStokesEuler.NavierStokes.CoordinateAlgebra

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Actual derivatives of reconstructed similarity profiles

The physical variables are `(t,s,z)`, with `s = r²/2`. Inner profiles use
`(X,η)`. All partial derivatives below are genuine Fréchet derivatives.
-/

noncomputable section

namespace NavierStokes.SimilarityProfile

open Set Filter
open scoped Topology ContDiff

abbrev PhysicalPoint := ℝ × (ℝ × ℝ)
abbrev InnerPoint := ℝ × ℝ
abbrev InnerProfile := InnerPoint → ℝ
abbrev PhysicalProfile := PhysicalPoint → ℝ

abbrev D := CoordinateAlgebra.D
abbrev d := CoordinateAlgebra.d
abbrev L := CoordinateAlgebra.L

def q (h : ℝ) (p : PhysicalPoint) : ℝ :=
  SimilarityCoordinates.coordinateQ (2 * h) (1 - p.1, p.2.2)

def eta (h : ℝ) (p : PhysicalPoint) : ℝ :=
  SimilarityCoordinates.coordinateEta (2 * h) (1 - p.1, p.2.2)

def X (h : ℝ) (p : PhysicalPoint) : ℝ := p.2.1 / q h p
def inner (h : ℝ) (p : PhysicalPoint) : InnerPoint := (X h p, eta h p)

def partialX (f : InnerProfile) (w : InnerPoint) : ℝ := fderiv ℝ f w (1, 0)
def partialEta (f : InnerProfile) (w : InnerPoint) : ℝ := fderiv ℝ f w (0, 1)

def T (h b : ℝ) (f : InnerProfile) (w : InnerPoint) : ℝ :=
  CoordinateAlgebra.timeCoeff b h w.2 w.1 (f w) (partialX f w) (partialEta f w)

def Z (h b : ℝ) (f : InnerProfile) (w : InnerPoint) : ℝ :=
  CoordinateAlgebra.axialCoeff b h w.2 w.1 (f w) (partialX f w) (partialEta f w)

def pullback (h b : ℝ) (f : InnerProfile) (p : PhysicalPoint) : ℝ :=
  q h p ^ b * f (inner h p)

def partialT (F : PhysicalProfile) (p : PhysicalPoint) : ℝ := fderiv ℝ F p (1, (0, 0))
def partialS (F : PhysicalProfile) (p : PhysicalPoint) : ℝ := fderiv ℝ F p (0, (1, 0))
def partialZ (F : PhysicalProfile) (p : PhysicalPoint) : ℝ := fderiv ℝ F p (0, (0, 1))

/--
@isnad1 id=eq.0h1v.s5.25e723bf30e8 from=translated src=- shape=e3c7b8ea vocab=2cd87c05
-/
theorem D_eq (h : ℝ) : (1 - 2 * h) / 2 = D h := by unfold D CoordinateAlgebra.D; ring

/--
@isnad1 id=lt.3h2v.s6.29c32b969775 from=translated src=- shape=013e679d vocab=a9f2c074
-/
theorem q_pos {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p.1 < 1) : 0 < q h p :=
  (SimilarityCoordinates.coordinateQ_spec (by linarith) (by linarith)
    (p := (1 - p.1, p.2.2)) (sub_pos.mpr hp)).1

/--
@isnad1 id=lt.3h2v.s6.341f9a7c5a98 from=translated src=- shape=a2a01634 vocab=863fc710
-/
theorem eta_sq_lt_one {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p.1 < 1) : eta h p ^ 2 < 1 :=
  SimilarityCoordinates.coordinateEta_sq_lt_one (by linarith) (by linarith)
    (p := (1 - p.1, p.2.2)) (sub_pos.mpr hp)

/--
@isnad1 id=lt.3h2v.s6.2a9bb1dcb645 from=translated src=- shape=8c3c6056 vocab=f697943c
-/
theorem L_pos {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p.1 < 1) : 0 < L h (eta h p) :=
  CoordinateAlgebra.L_pos hh.le hh1 (eta_sq_lt_one hh hh1 hp).le

/--
@isnad1 id=contdiff.3h2v.s7.deee5062a07a from=translated src=- shape=1b2fa824 vocab=a755db14
-/
theorem q_smoothAt {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p.1 < 1) : ContDiffAt ℝ ∞ (q h) p := by
  exact (SimilarityCoordinates.coordinateQ_smooth (by linarith) (by linarith)
    (p := (1 - p.1, p.2.2)) (sub_pos.mpr hp)).comp p
      ((contDiffAt_const.sub contDiffAt_fst).prodMk contDiffAt_snd.snd)

/--
@isnad1 id=contdiff.3h2v.s7.99ebc1a65b2e from=translated src=- shape=1b2fa824 vocab=f9384bf4
-/
theorem eta_smoothAt {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p.1 < 1) : ContDiffAt ℝ ∞ (eta h) p := by
  exact (SimilarityCoordinates.coordinateEta_smooth (by linarith) (by linarith)
    (p := (1 - p.1, p.2.2)) (sub_pos.mpr hp)).comp p
      ((contDiffAt_const.sub contDiffAt_fst).prodMk contDiffAt_snd.snd)

/--
@isnad1 id=contdiff.3h2v.s7.1d015a3ca81b from=translated src=- shape=66abc280 vocab=477dc099
-/
theorem inner_smoothAt {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p.1 < 1) : ContDiffAt ℝ ∞ (inner h) p := by
  exact (contDiffAt_snd.fst.div (q_smoothAt hh hh1 hp) (q_pos hh hh1 hp).ne').prodMk
    (eta_smoothAt hh hh1 hp)

/--
@isnad1 id=contdiff.4h5v.s7.9428b7c9ce46 from=translated src=- shape=5bfeaa61 vocab=a7c83da9
-/
theorem pullback_smoothAt {h b : ℝ} {f : InnerProfile} {n : ℕ∞}
    (hh : 0 < h) (hh1 : h < 1 / 2) {p : PhysicalPoint} (hp : p.1 < 1)
    (hf : ContDiffAt ℝ n f (inner h p)) : ContDiffAt ℝ n (pullback h b f) p := by
  have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : n ≤ (⊤ : ℕ∞))
  exact (((q_smoothAt hh hh1 hp).of_le hn).rpow_const_of_ne (q_pos hh hh1 hp).ne').mul
    (hf.comp p ((inner_smoothAt hh hh1 hp).of_le hn))

/--
@isnad1 id=differen.4h4v.s8.f65e51d35c83 from=translated src=- shape=25894d15 vocab=28dc0481
-/
theorem pullback_differentiableAt {h b : ℝ} {f : InnerProfile}
    (hh : 0 < h) (hh1 : h < 1 / 2) {p : PhysicalPoint} (hp : p.1 < 1)
    (hf : DifferentiableAt ℝ f (inner h p)) : DifferentiableAt ℝ (pullback h b f) p := by
  exact (((q_smoothAt hh hh1 hp).differentiableAt (by simp)).rpow_const
    (Or.inl (q_pos hh hh1 hp).ne')).mul
      (hf.comp p ((inner_smoothAt hh hh1 hp).differentiableAt (by simp)))

/--
@isnad1 id=hasderiv.3h2v.s6.04b864dfba87 from=translated src=- shape=d78e893d vocab=719cec1c
-/
theorem q_hasDerivAt_time {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p.1 < 1) :
    HasDerivAt (fun t => q h (t, p.2)) (CoordinateAlgebra.qTime h (eta h p)) p.1 := by
  simpa only [q, eta, CoordinateAlgebra.qTime, CoordinateAlgebra.L] using
    SimilarityCoordinates.coordinateQ_hasDerivAt_time_L (a := 2 * h)
      (z := p.2.2) (by linarith) (by linarith) hp

/--
@isnad1 id=hasderiv.3h2v.s6.4497b6d890b2 from=translated src=- shape=d986f8e0 vocab=4e2528d1
-/
theorem eta_hasDerivAt_time {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p.1 < 1) :
    HasDerivAt (fun t => eta h (t, p.2))
      (CoordinateAlgebra.etaTime (q h p) h (eta h p)) p.1 := by
  simpa only [q, eta, CoordinateAlgebra.etaTime, CoordinateAlgebra.L, D_eq] using
    SimilarityCoordinates.coordinateEta_hasDerivAt_time (a := 2 * h)
      (z := p.2.2) (by linarith) (by linarith) hp

/--
@isnad1 id=hasderiv.3h2v.s6.1c4a9f877e83 from=translated src=- shape=52dc12c5 vocab=40a1eaba
-/
theorem X_hasDerivAt_time {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p.1 < 1) :
    HasDerivAt (fun t => X h (t, p.2))
      (CoordinateAlgebra.xTime (q h p) h (eta h p) (X h p)) p.1 := by
  simpa only [q, eta, X, CoordinateAlgebra.xTime, CoordinateAlgebra.L,
    SimilarityCoordinates.coordinateX] using
    SimilarityCoordinates.coordinateX_hasDerivAt_time (a := 2 * h)
      (s := p.2.1) (z := p.2.2) (by linarith) (by linarith) hp

/--
@isnad1 id=hasderiv.3h2v.s7.bebc8a7e67c0 from=translated src=- shape=f88215ca vocab=ca756e1a
-/
theorem q_hasDerivAt_z {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p.1 < 1) :
    HasDerivAt (fun z => q h (p.1, (p.2.1, z)))
      (CoordinateAlgebra.qAxial (q h p) h (eta h p)) p.2.2 := by
  rw [CoordinateAlgebra.qAxial_rpow (q_pos hh hh1 hp)]
  simpa only [q, eta, CoordinateAlgebra.L, D_eq] using
    SimilarityCoordinates.coordinateQ_hasDerivAt_z_L (a := 2 * h)
      (τ := 1 - p.1) (z := p.2.2) (by linarith) (by linarith) (sub_pos.mpr hp)

/--
@isnad1 id=hasderiv.3h2v.s7.737fca3b2067 from=translated src=- shape=f54fb836 vocab=55738242
-/
theorem eta_hasDerivAt_z {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p.1 < 1) :
    HasDerivAt (fun z => eta h (p.1, (p.2.1, z)))
      (CoordinateAlgebra.etaAxial (q h p) h (eta h p)) p.2.2 := by
  simpa only [q, eta, CoordinateAlgebra.etaAxial, CoordinateAlgebra.L,
    CoordinateAlgebra.d, D_eq] using
    SimilarityCoordinates.coordinateEta_hasDerivAt_z_L (a := 2 * h)
      (τ := 1 - p.1) (z := p.2.2) (by linarith) (by linarith) (sub_pos.mpr hp)

/--
@isnad1 id=hasderiv.3h2v.s7.7a47c88a4ee8 from=translated src=- shape=1cf30aca vocab=36120d1d
-/
theorem X_hasDerivAt_z {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p.1 < 1) :
    HasDerivAt (fun z => X h (p.1, (p.2.1, z)))
      (CoordinateAlgebra.xAxial (q h p) h (eta h p) (X h p)) p.2.2 := by
  simpa only [q, eta, X, CoordinateAlgebra.xAxial, CoordinateAlgebra.L,
    SimilarityCoordinates.coordinateX, D_eq] using
    SimilarityCoordinates.coordinateX_hasDerivAt_z (a := 2 * h)
      (s := p.2.1) (τ := 1 - p.1) (z := p.2.2)
      (by linarith) (by linarith) (sub_pos.mpr hp)

/--
@isnad1 id=eq.0h3v.s8.3783b6bab631 from=translated src=- shape=660ef331 vocab=92987199
-/
theorem fderiv_inner_apply (f : InnerProfile) (w v : InnerPoint) :
    fderiv ℝ f w v = partialX f w * v.1 + partialEta f w * v.2 := by
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  simp only [smul_eq_mul, partialX, partialEta]
  ring

/-- The physical time derivative, obtained by product and chain rules.
@isnad1 id=hasderiv.4h4v.s7.1af2b504459d from=translated src=- shape=904987f2 vocab=95a26df3
-/
theorem hasDerivAt_pullback_time {h b : ℝ} {f : InnerProfile}
    (hh : 0 < h) (hh1 : h < 1 / 2) {p : PhysicalPoint} (hp : p.1 < 1)
    (hf : DifferentiableAt ℝ f (inner h p)) :
    HasDerivAt (fun t => pullback h b f (t, p.2))
      (pullback h (b - 1) (T h b f) p) p.1 := by
  have hc := hf.hasFDerivAt.comp_hasDerivAt p.1
    ((X_hasDerivAt_time hh hh1 hp).prodMk (eta_hasDerivAt_time hh hh1 hp))
  have hm := ((q_hasDerivAt_time hh hh1 hp).rpow_const
    (p := b) (Or.inl (q_pos hh hh1 hp).ne')).mul hc
  rw [fderiv_inner_apply] at hm
  have he := CoordinateAlgebra.time_chain_coefficient (q_pos hh hh1 hp)
    b h (eta h p) (X h p) (f (inner h p)) (partialX f (inner h p)) (partialEta f (inner h p))
  have hr : CoordinateAlgebra.qTime h (eta h p) * b * q h p ^ (b - 1) * f (inner h p) +
      q h p ^ b * (partialX f (inner h p) * CoordinateAlgebra.xTime (q h p) h (eta h p) (X h p) +
        partialEta f (inner h p) * CoordinateAlgebra.etaTime (q h p) h (eta h p)) =
      pullback h (b - 1) (T h b f) p := by
    simpa only [pullback, T, inner, mul_comm, mul_left_comm, mul_assoc] using he
  exact hm.congr_deriv hr

/-- The physical axial derivative, including the change of both inner coordinates.
@isnad1 id=hasderiv.4h4v.s7.a4d5c363f6de from=translated src=- shape=437514ae vocab=f6736803
-/
theorem hasDerivAt_pullback_z {h b : ℝ} {f : InnerProfile}
    (hh : 0 < h) (hh1 : h < 1 / 2) {p : PhysicalPoint} (hp : p.1 < 1)
    (hf : DifferentiableAt ℝ f (inner h p)) :
    HasDerivAt (fun z => pullback h b f (p.1, (p.2.1, z)))
      (pullback h (b - D h) (Z h b f) p) p.2.2 := by
  have hc := hf.hasFDerivAt.comp_hasDerivAt p.2.2
    ((X_hasDerivAt_z hh hh1 hp).prodMk (eta_hasDerivAt_z hh hh1 hp))
  have hm := ((q_hasDerivAt_z hh hh1 hp).rpow_const
    (p := b) (Or.inl (q_pos hh hh1 hp).ne')).mul hc
  rw [fderiv_inner_apply] at hm
  have he := CoordinateAlgebra.axial_chain_coefficient (q_pos hh hh1 hp)
    b h (eta h p) (X h p) (f (inner h p)) (partialX f (inner h p)) (partialEta f (inner h p))
  have hr : CoordinateAlgebra.qAxial (q h p) h (eta h p) * b * q h p ^ (b - 1) * f (inner h p) +
      q h p ^ b * (partialX f (inner h p) * CoordinateAlgebra.xAxial (q h p) h (eta h p) (X h p) +
        partialEta f (inner h p) * CoordinateAlgebra.etaAxial (q h p) h (eta h p)) =
      pullback h (b - D h) (Z h b f) p := by
    simpa only [pullback, Z, inner, mul_comm, mul_left_comm, mul_assoc] using he
  exact hm.congr_deriv hr

/--
@isnad1 id=hasderiv.4h4v.s7.4dcda4bb4fe0 from=translated src=- shape=87aa27ce vocab=c050df26
-/
theorem hasDerivAt_pullback_s {h b : ℝ} {f : InnerProfile}
    (hh : 0 < h) (hh1 : h < 1 / 2) {p : PhysicalPoint} (hp : p.1 < 1)
    (hf : DifferentiableAt ℝ f (inner h p)) :
    HasDerivAt (fun s => pullback h b f (p.1, (s, p.2.2)))
      (pullback h (b - 1) (partialX f) p) p.2.1 := by
  have hx : HasDerivAt (fun s => s / q h p) (1 / q h p) p.2.1 :=
    (hasDerivAt_id p.2.1).div_const _
  have hc := hf.hasFDerivAt.comp_hasDerivAt p.2.1 (hx.prodMk (hasDerivAt_const p.2.1 (eta h p)))
  have hm := hc.const_mul (q h p ^ b)
  rw [fderiv_inner_apply] at hm
  have he : q h p ^ b * (partialX f (inner h p) * (1 / q h p) + partialEta f (inner h p) * 0) =
      pullback h (b - 1) (partialX f) p := by
    rw [pullback, Real.rpow_sub_one (q_pos hh hh1 hp).ne']
    ring
  exact hm.congr_deriv he

/-- Joint-coordinate time partial, in the same convention as AxisymmetricResidual.
@isnad1 id=eq.4h4v.s7.bcc1dda15ded from=translated src=- shape=e7671467 vocab=88171e4f
-/
theorem partialT_pullback {h b : ℝ} {f : InnerProfile}
    (hh : 0 < h) (hh1 : h < 1 / 2) {p : PhysicalPoint} (hp : p.1 < 1)
    (hf : DifferentiableAt ℝ f (inner h p)) :
    partialT (pullback h b f) p = pullback h (b - 1) (T h b f) p := by
  have hc := (pullback_differentiableAt (b := b) hh hh1 hp hf).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  exact hc.unique (hasDerivAt_pullback_time hh hh1 hp hf)

/--
@isnad1 id=eq.4h4v.s7.5f708db67f88 from=translated src=- shape=e9a8cf44 vocab=d8a30aa7
-/
theorem partialS_pullback {h b : ℝ} {f : InnerProfile}
    (hh : 0 < h) (hh1 : h < 1 / 2) {p : PhysicalPoint} (hp : p.1 < 1)
    (hf : DifferentiableAt ℝ f (inner h p)) :
    partialS (pullback h b f) p = pullback h (b - 1) (partialX f) p := by
  have hc := (pullback_differentiableAt (b := b) hh hh1 hp hf).hasFDerivAt.comp_hasDerivAt p.2.1
    ((hasDerivAt_const p.2.1 p.1).prodMk
      ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2)))
  exact hc.unique (hasDerivAt_pullback_s hh hh1 hp hf)

/--
@isnad1 id=eq.4h4v.s7.5863e15b73b3 from=translated src=- shape=3ee1bea9 vocab=a51228da
-/
theorem partialZ_pullback {h b : ℝ} {f : InnerProfile}
    (hh : 0 < h) (hh1 : h < 1 / 2) {p : PhysicalPoint} (hp : p.1 < 1)
    (hf : DifferentiableAt ℝ f (inner h p)) :
    partialZ (pullback h b f) p = pullback h (b - D h) (Z h b f) p := by
  have hc := (pullback_differentiableAt (b := b) hh hh1 hp hf).hasFDerivAt.comp_hasDerivAt p.2.2
    ((hasDerivAt_const p.2.2 p.1).prodMk
      ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2)))
  exact hc.unique (hasDerivAt_pullback_z hh hh1 hp hf)

/--
@isnad1 id=contdiff.2h4v.s7.96480de1dea7 from=translated src=- shape=77d4de46 vocab=176d5d05
-/
theorem partialX_smoothAt {f : InnerProfile} {w : InnerPoint} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f w) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (partialX f) w :=
  (hf.fderiv_right hmn).clm_apply contDiffAt_const

/--
@isnad1 id=contdiff.2h4v.s7.1a39784a03e9 from=translated src=- shape=77d4de46 vocab=6b33a606
-/
theorem partialEta_smoothAt {f : InnerProfile} {w : InnerPoint} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f w) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (partialEta f) w :=
  (hf.fderiv_right hmn).clm_apply contDiffAt_const

/-- A local `C²` profile gives the local `C¹` axial coefficient required
for the second physical derivative. The denominator condition is explicit.
@isnad1 id=contdiff.2h4v.s7.c5f445e27fc6 from=translated src=- shape=4825de83 vocab=61b721d3
-/
theorem Z_smoothAt {h b : ℝ} {f : InnerProfile} {w : InnerPoint}
    (hf : ContDiffAt ℝ 2 f w) (hL : L h w.2 ≠ 0) :
    ContDiffAt ℝ 1 (Z h b f) w := by
  have hf₁ : ContDiffAt ℝ 1 f w := hf.of_le (by norm_num)
  have hx : ContDiffAt ℝ 1 (partialX f) w := partialX_smoothAt hf (by norm_num)
  have hη : ContDiffAt ℝ 1 (partialEta f) w := partialEta_smoothAt hf (by norm_num)
  exact ((((contDiffAt_const.mul contDiffAt_snd).mul contDiffAt_const).mul hf₁).add
    ((contDiffAt_const.sub (contDiffAt_snd.pow 2)).mul hη) |>.sub
    (((contDiffAt_const.mul contDiffAt_snd).mul contDiffAt_fst).mul hx)).div
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_snd.pow 2))) hL

/--
@isnad1 id=contdiff.2h4v.s7.bb8c3ef8fa8b from=translated src=- shape=4825de83 vocab=87cfb152
-/
theorem T_smoothAt {h b : ℝ} {f : InnerProfile} {w : InnerPoint}
    (hf : ContDiffAt ℝ 2 f w) (hL : L h w.2 ≠ 0) :
    ContDiffAt ℝ 1 (T h b f) w := by
  have hf₁ : ContDiffAt ℝ 1 f w := hf.of_le (by norm_num)
  have hx : ContDiffAt ℝ 1 (partialX f) w := partialX_smoothAt hf (by norm_num)
  have hη : ContDiffAt ℝ 1 (partialEta f) w := partialEta_smoothAt hf (by norm_num)
  exact (((contDiffAt_const.mul hf₁).add ((contDiffAt_const.mul contDiffAt_snd).mul hη)).add
    (contDiffAt_fst.mul hx)).div
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_snd.pow 2))) hL

/--
@isnad1 id=eventual.4h3v.s7.503efd31a223 from=translated src=- shape=0f044e93 vocab=1621c820
-/
theorem eventually_C2_inner {h : ℝ} {f : InnerProfile}
    (hh : 0 < h) (hh1 : h < 1 / 2) {p : PhysicalPoint} (hp : p.1 < 1)
    (hf : ContDiffAt ℝ 2 f (inner h p)) :
    ∀ᶠ p' in 𝓝 p, ContDiffAt ℝ 2 f (inner h p') :=
  (inner_smoothAt hh hh1 hp).continuousAt.eventually (hf.eventually (by norm_num))

/--
@isnad1 id=eq.4h4v.s7.d142bf0353d7 from=translated src=- shape=b1b7563e vocab=36c31dfb
-/
theorem partialS_partialS_pullback {h b : ℝ} {f : InnerProfile}
    (hh : 0 < h) (hh1 : h < 1 / 2) {p : PhysicalPoint} (hp : p.1 < 1)
    (hf : ContDiffAt ℝ 2 f (inner h p)) :
    partialS (partialS (pullback h b f)) p =
      pullback h (b - 2) (partialX (partialX f)) p := by
  have heq : partialS (pullback h b f) =ᶠ[𝓝 p] pullback h (b - 1) (partialX f) := by
    filter_upwards [eventually_C2_inner hh hh1 hp hf,
      continuousAt_fst.eventually (Iio_mem_nhds hp)] with y hfy hyt
    exact partialS_pullback hh hh1 hyt (hfy.differentiableAt (by norm_num))
  change (fderiv ℝ (partialS (pullback h b f)) p) (0, (1, 0)) = _
  rw [heq.fderiv_eq]
  change partialS (pullback h (b - 1) (partialX f)) p = _
  rw [partialS_pullback hh hh1 hp
    ((partialX_smoothAt hf (m := 1) (by norm_num)).differentiableAt (by norm_num))]
  rw [show b - 1 - 1 = b - 2 by ring]

/-- The complete iterated axial chain rule for the actual reconstructed profile.
@isnad1 id=eq.4h4v.s7.0269d1c7362e from=translated src=- shape=10067263 vocab=c65196d1
-/
theorem partialZ_partialZ_pullback {h b : ℝ} {f : InnerProfile}
    (hh : 0 < h) (hh1 : h < 1 / 2) {p : PhysicalPoint} (hp : p.1 < 1)
    (hf : ContDiffAt ℝ 2 f (inner h p)) :
    partialZ (partialZ (pullback h b f)) p =
      pullback h (b - 2 * D h) (Z h (b - D h) (Z h b f)) p := by
  have heq : partialZ (pullback h b f) =ᶠ[𝓝 p] pullback h (b - D h) (Z h b f) := by
    filter_upwards [eventually_C2_inner hh hh1 hp hf,
      continuousAt_fst.eventually (Iio_mem_nhds hp)] with y hfy hyt
    exact partialZ_pullback hh hh1 hyt (hfy.differentiableAt (by norm_num))
  change (fderiv ℝ (partialZ (pullback h b f)) p) (0, (0, 1)) = _
  rw [heq.fderiv_eq]
  change partialZ (pullback h (b - D h) (Z h b f)) p = _
  rw [partialZ_pullback hh hh1 hp
    ((Z_smoothAt hf (L_pos hh hh1 hp).ne').differentiableAt (by norm_num))]
  rw [show b - D h - D h = b - 2 * D h by ring]

/-- The natural open physical domain associated to an open inner-profile domain.-/
def physicalDomain (h : ℝ) (U : Set InnerPoint) : Set PhysicalPoint :=
  {p | p.1 < 1 ∧ inner h p ∈ U}

/--
@isnad1 id=isopen.3h2v.s6.de5d6f963eba from=translated src=- shape=f0381e96 vocab=cafe4811
-/
theorem isOpen_physicalDomain {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {U : Set InnerPoint} (hU : IsOpen U) : IsOpen (physicalDomain h U) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hi : ∀ᶠ y in 𝓝 p, inner h y ∈ U :=
    (inner_smoothAt hh hh1 hp.1).continuousAt.eventually (hU.mem_nhds hp.2)
  filter_upwards [continuousAt_fst.eventually (Iio_mem_nhds hp.1), hi] with y hy hyU
  exact ⟨hy, hyU⟩

/-- Joint smoothness in `(t,s,z)` on the open coordinate domain; no global
smooth extension through the singular time or the edge of the profile is assumed.
@isnad1 id=contdiff.4h5v.s7.a948699d8dc0 from=translated src=- shape=d2ff6e06 vocab=0e915aae
-/
theorem pullback_smoothOn {h b : ℝ} {f : InnerProfile} {n : ℕ∞}
    (hh : 0 < h) (hh1 : h < 1 / 2) {U : Set InnerPoint} (hU : IsOpen U)
    (hf : ContDiffOn ℝ n f U) : ContDiffOn ℝ n (pullback h b f) (physicalDomain h U) := by
  intro p hp
  exact (pullback_smoothAt hh hh1 hp.1 (hf.contDiffAt (hU.mem_nhds hp.2))).contDiffWithinAt

end NavierStokes.SimilarityProfile
