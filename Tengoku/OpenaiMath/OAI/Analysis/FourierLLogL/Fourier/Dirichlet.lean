import Tengoku.OpenaiMath.OAI.Analysis.FourierLLogL.Fourier.Scale
/-! # Comparing the Fourier projections to the averaged Haar kernel -/

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Period
noncomputable section

def centerWin : Set ℝ := Ico (-1/2) (1/2)

def ang (u t : ℝ) : ℝ := u * (2*π*t)

/--
@isnad1 id=eq.0h2v.s5.7d2624375162 from=translated src=- shape=ec2a2785 vocab=c7ec9f03
-/
lemma phase_trig (u t : ℝ) :
    phase u t = ↑(Real.cos (ang u t)) + ↑(Real.sin (ang u t)) * Complex.I := by
  unfold phase ang
  rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/--
@isnad1 id=eq.0h3v.s5.2efe47065ee5 from=translated src=- shape=0f81acda vocab=0a46058e
-/
lemma phase_sub (u x y : ℝ) :
    phase u (x-y) = phase u x * phase (-u) y := by
  rw [sub_eq_add_neg, phase_add]
  unfold phase
  simp

def dirichlet (N : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), phase k t

/--
@isnad1 id=continuo.0h1v.s4.dbab4dec7812 from=translated src=- shape=7000f90d vocab=1775f31a
-/
lemma dirichlet_cont (N : ℕ) : Continuous (dirichlet N) := by
  apply continuous_finsetSum
  exact fun _ _ => phase_cont _

/--
@isnad1 id=le.0h2v.s5.2128f98677bf from=translated src=- shape=a90aa9d4 vocab=b9e08350
-/
lemma dirichlet_bound (N : ℕ) (t : ℝ) :
    ‖dirichlet N t‖ ≤ 2*(N:ℝ)+1 := by
  refine (norm_sum_le _ _).trans ?_
  simp only [phase_unimod, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
  exact_mod_cast (by omega : ((N:ℤ)+1-(-(N:ℤ))).toNat ≤ 2*N+1)

/--
@isnad1 id=eq.0h2v.s6.d81f0414858c from=translated src=- shape=38ce3e9d vocab=3bd71539
-/
lemma dirichlet_succ (N : ℕ) (t : ℝ) :
    dirichlet (N+1) t = dirichlet N t + ↑(2 * Real.cos (ang (N+1:ℕ) t)) := by
  unfold dirichlet
  let M : ℤ := N
  have heq : Finset.Icc (-((N+1:ℕ):ℤ)) ((N+1:ℕ):ℤ) =
      insert (M+1) (insert (-M-1) (Finset.Icc (-M) M)) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_Icc]
    dsimp [M]; omega
  have h1 : M+1 ∉ insert (-M-1) (Finset.Icc (-M) M) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    dsimp [M]; omega
  have h2 : -M-1 ∉ Finset.Icc (-M) M := by
    simp only [Finset.mem_Icc]; omega
  rw [heq, Finset.sum_insert h1, Finset.sum_insert h2]
  have h3 : ang ((↑(-M-1) : ℝ)) t = -ang (N+1:ℕ) t := by unfold M ang; push_cast; ring
  have h4 : ((↑(M+1):ℝ)) = ((N+1:ℕ):ℝ) := by simp [M]
  rw [phase_trig, phase_trig, h3, h4, Real.sin_neg, Real.cos_neg, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  dsimp only [M]
  ring

/--
@isnad1 id=eq.0h2v.s5.a5d456f0ebd1 from=translated src=- shape=a3bf87dc vocab=58b329e9
-/
lemma dirichlet_sin (N : ℕ) (t : ℝ) :
    dirichlet N t * ↑(Real.sin (π*t)) = ↑(Real.sin (ang N t + π*t)) := by
  induction N with
  | zero => simp [dirichlet, phase, ang]
  | succ n ih =>
    rw [dirichlet_succ, add_mul, ih, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    have H : ang n t + π*t = ang (n+1:ℕ) t - π*t := by
      unfold ang; push_cast; ring
    rw [H, Real.sin_sub, Real.sin_add]
    ring

/--
@isnad1 id=le.1h1v.s5.cdbf20580974 from=translated src=- shape=82f1e7c7 vocab=076e99a1
-/
lemma sin_posabs {q : ℝ} (hq : |q| ≤ π/2) :
    |q|/2 ≤ |Real.sin q| := by
  have H := Real.mul_abs_le_abs_sin hq
  apply le_trans _ H
  have hc : 1/2 ≤ 2 / (π:ℝ) := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  nlinarith [abs_nonneg q]

/--
@isnad1 id=eq.2h2v.s6.5bf9473c351e from=translated src=- shape=0b6813cb vocab=1a5d3171
-/
lemma dirichlet_id (N : ℕ) {t : ℝ} (ht : t ∈ centerWin) (hn : t ≠ 0) :
    dirichlet N t = ↑(Real.cos (ang N t) +
      Real.sin (ang N t) * (Real.cos (π*t) / Real.sin (π*t))) := by
  have hh : |π*t| ≤ π/2 := by
    rcases ht with ⟨h1,h2⟩
    rw [abs_le]; constructor <;> nlinarith [Real.pi_pos]
  have hsin : Real.sin (π*t) ≠ 0 := by
    have H1 := abs_pos.mpr (mul_ne_zero Real.pi_pos.ne' hn)
    have H2 := sin_posabs hh
    intro h
    rw [h,abs_zero] at H2
    linarith
  have H := dirichlet_sin N t
  apply mul_right_cancel₀ (by exact_mod_cast hsin : (↑(Real.sin (π*t)) : ℂ) ≠ 0)
  rw [H, ← Complex.ofReal_mul, Real.sin_add]; congr 1; field_simp; ring

/--
@isnad1 id=le.2h1v.s6.d4937ded1869 from=translated src=- shape=1a513feb vocab=fe70cf3a
-/
lemma cot_error {q : ℝ} (hq : |q| ≤ π/2) (hn : q ≠ 0) :
    |Real.cos q / Real.sin q - 1/q| ≤ 4 := by
  have hk := sin_posabs hq
  have hp : 0 < |q| := abs_pos.mpr hn
  have hs' : 0 < |Real.sin q| := by linarith
  have hs : Real.sin q ≠ 0 := abs_pos.mp hs'
  have h2 : |q| ≤ 2 := by linarith [Real.pi_lt_four]
  have hcos : |Real.cos q - 1| ≤ |q|^2 / 2 := by
    rw [abs_le, sq_abs]
    constructor
    · linarith [@Real.one_sub_sq_div_two_le_cos q]
    · nlinarith [Real.cos_le_one q]
  have H : |q * Real.cos q - Real.sin q| ≤ |q|^3 := by
    rw [show q * Real.cos q - Real.sin q = q * (Real.cos q - 1) + (q-Real.sin q) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    calc
      _ ≤ |q| * (|q|^2/2) + |q|^3/6 := add_le_add
        (mul_le_mul_of_nonneg_left hcos hp.le) (Real.abs_sub_sin_le q)
      _ ≤ _ := by nlinarith [pow_pos hp 3]
  rw [show Real.cos q / Real.sin q - 1/q = (q*Real.cos q - Real.sin q)/(q*Real.sin q) by field_simp,
    abs_div, abs_mul]
  apply (div_le_iff₀ (mul_pos hp hs')).mpr
  exact H.trans (by nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg |q|)])

def κfactor := 1 / (π * constK)

/--
@isnad1 id=le.0h0v.s4.83139efc5eb8 from=translated src=- shape=3701a056 vocab=021050f5
-/
lemma κfactor_bound : |κfactor| ≤ 4 := by
  unfold κfactor constK
  rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]
  rw [div_le_iff₀ (by positivity)]
  norm_num
  linarith [Real.two_le_pi]

/-- Dirichlet profile minus rescaled approximate Hilbert profile modulated by sine.-/
def diffK (δ : ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  centerWin.indicator (dirichlet N) t -
    ↑(κfactor * kernel δ t * Real.sin (ang N t))

end
end FourierLLogL.Period

end OAI
