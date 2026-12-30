import Tengoku.OpenaiMath.OAI.Analysis.FourierLLogL.Weak.Modular

noncomputable section
open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology

namespace OAI

namespace FourierLLogL.Weak
open Real
open scoped Classical
variable {f : Torus → ℂ}

def piece (f : Torus→ℂ) : ℕ → Torus → ℂ
| 0 => boundedPart f
| j+1 => heightLayer f j
def grit (j : ℕ) : ℝ := (1/4:ℝ)^j
/--
@isnad1 id=lt.0h1v.s3.7718d1999943 from=translated src=- shape=b9369acb vocab=af07e2bd
-/
lemma grit_pos (j : ℕ) : 0 < grit j := by unfold grit; positivity
/--
@isnad1 id=summable.0h0v.s5.7aa4f8246d07 from=translated src=- shape=7d9aaacc vocab=f0b37d96
-/
lemma grits : Summable (fun j => (2:ℝ)^(j+1) * grit j) := by
  simp only [grit,pow_succ]
  apply Summable.congr ( (summable_geometric_of_norm_lt_one (by norm_num : ‖(2:ℝ)*(1/4)‖ < 1)).mul_right 2)
  intro n; rw [mul_pow]; ring

private lemma grit_height (j : ℕ) :
    Real.exp ((2:ℝ)^(j+2)) ≤ grit j * Real.exp ((2:ℝ)^(j+4)) := by
  have hj : (j:ℝ) ≤ (2:ℝ)^j := by exact_mod_cast (Nat.lt_two_pow_self (n:=j)).le
  have hex : (4:ℝ)^j ≤ Real.exp ((3:ℝ) * j) := by
    have h3 := Real.add_one_le_exp 3
    rw [mul_comm 3, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num at h3; linarith) _
  have Hmul : (4:ℝ)^j * Real.exp ((2:ℝ)^(j+2)) ≤ Real.exp ((2:ℝ)^(j+4)) := by
    refine (mul_le_mul_of_nonneg_right hex (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_monotone
    simp only [pow_add]
    linarith
  simp only [grit, one_div, inv_pow, ← div_eq_inv_mul]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<4^j)).mpr
  rw [mul_comm]
  exact Hmul

def allowance (f : Torus → ℂ) : ℕ → ℝ
| 0 => exp 2
| j+1 => heightLayerMass f j + grit j
/--
@isnad1 id=other.1h2v.s7.35e11440adc6 from=translated src=- shape=da75347a vocab=8fcc5b06
-/
lemma taxpayer (h : inside f) (j : ℕ) :
    let w := allowance f j; let F := piece f j
    0<w ∧ Integrable F circleMeasure ∧ (∫ x,‖F x‖ ∂circleMeasure) ≤ w ∧
      ∀ x, ‖F x‖ ≤ w*exp ((2:ℝ)^(j+4)) := by
  intro w F
  cases j with
  | zero =>
    have hi := h.1.boundedPart_integrable
    refine ⟨exp_pos _,hi,?_,fun x => (norm_boundedPart_le _ _).trans ?_⟩
    · apply le_trans (integral_mono hi.norm (integrable_const (μ:=circleMeasure) w)
        (norm_boundedPart_le _)) (by simp)
    · exact le_mul_of_one_le_right (exp_pos 2).le (one_le_exp (by positivity))
  | succ j =>
    have Hi := heightLayerMass_nonneg f j
    have he : grit j ≤ w := le_add_of_nonneg_left Hi
    refine ⟨lt_of_lt_of_le (grit_pos j) he,h.1.heightLayer_integrable _,?_,?_⟩
    · rw [show F=heightLayer f j from rfl]
      rw [← heightLayerMass_eq_integral_norm h.1]
      exact le_add_of_nonneg_right (grit_pos j).le
    intro x
    apply le_trans (le_trans (norm_heightLayer_le f j x) (grit_height j))
    apply mul_le_mul he (exp_monotone ?_) (exp_pos _).le (le_trans (grit_pos j).le he)
    exact pow_le_pow_right₀ (by norm_num) (by omega)

def tollMax : ℝ := exp 2 + 1 + ∑' j, (2:ℝ)^(j+1)*grit j

end FourierLLogL.Weak

end OAI
