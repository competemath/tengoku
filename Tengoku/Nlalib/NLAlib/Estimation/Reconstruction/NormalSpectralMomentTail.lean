import Tengoku.Nlalib.NLAlib.Estimation.Reconstruction.NormalEmpiricalSpectralLaw
import Tengoku.Nlalib.NLAlib.Probability.Gaussian.Concentration.ComplexSphereDiagonal
import Tengoku.Nlalib.NLAlib.Polynomial.FunctionApproximation.ChebyshevBounds
import Tengoku.Nlalib.NLAlib.Probability.Transforms.TensorChebyshevMomentWasserstein
import Tengoku.Nlalib.NLAlib.Probability.Transforms.TensorChebyshevLattice

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Native normal spectral-moment concentration

The weighted law uses the actual random starting vector. Unitary invariance
transfers the finite diagonal sphere estimate to native spectral integrals.
-/

noncomputable section namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Real Matrix
namespace Tengoku.Nlalib.NLAlib
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The explicit deviation radius in the normal spectral-density card.-/
def normalTensorMomentRadius (n M : ℕ) (δ : ℝ) : ℝ :=
  sqrt ((8/(2*(n : ℝ)-1))*log ((2*((M+1)^2-1 : ℕ) : ℝ)/δ))

/-- The radius is strictly positive throughout the card's parameter range.
@isnad1 id=lt.4h3v.s5.3f7afd0887fd from=translated src=- shape=372cb1d8 vocab=4e63d74d
-/
theorem normalTensorMomentRadius_pos {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) : 0 < normalTensorMomentRadius n M δ := by
  have hnp : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hKnat : 1 ≤ (M+1)^2-1 := by
    have : 4 ≤ (M+1)^2 := by nlinarith
    omega
  have hK : (1 : ℝ) ≤ ((M+1)^2-1 : ℕ) := by exact_mod_cast hKnat
  have hden : 0 < 2*(n : ℝ)-1 := by linarith
  apply sqrt_pos.mpr
  apply mul_pos (div_pos (by norm_num) hden)
  apply log_pos
  exact (one_lt_div hδ).mpr (by linarith)

/-- The stronger quadratic-form exponent pays the complete simultaneous
failure budget at the source's explicit radius.
@isnad1 id=le.4h3v.s7.3c20ee8488b9 from=translated src=- shape=ec5891ae vocab=8304b5b1
-/
theorem card_mul_exp_normalTensorMomentRadius_le {n M : ℕ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    (((M+1)^2-1 : ℕ) : ℝ)*(2*exp (-(n : ℝ)*(normalTensorMomentRadius n M δ)^2/2)) ≤ δ := by
  let K : ℝ := ((M+1)^2-1 : ℕ)
  have hnp : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hKnat : 1 ≤ (M+1)^2-1 := by
    have : 4 ≤ (M+1)^2 := by nlinarith
    omega
  have hK : (1 : ℝ) ≤ K := by dsimp [K];exact_mod_cast hKnat
  have hden : 0 < 2*(n : ℝ)-1 := by linarith
  have harg : 1 < 2*K/δ := (one_lt_div hδ).mpr (by linarith)
  have hl : 0 < log (2*K/δ) := log_pos harg
  have hsq : normalTensorMomentRadius n M δ ^ 2 =
      8/(2*(n : ℝ)-1)*log (2*K/δ) := by
    unfold normalTensorMomentRadius
    exact sq_sqrt (mul_nonneg (by positivity) hl.le)
  have hc : 1 ≤ 4*(n : ℝ)/(2*(n : ℝ)-1) := (le_div_iff₀ hden).mpr (by linarith)
  have hexp : exp (-(n : ℝ)*(normalTensorMomentRadius n M δ)^2/2) ≤ δ/(2*K) := by
    calc
      _ ≤ exp (-log (2*K/δ)) := by
        apply exp_le_exp.mpr
        rw [hsq]
        have h := mul_le_mul_of_nonneg_right hc hl.le
        calc
          _ = -(4*(n : ℝ)/(2*(n : ℝ)-1)*log (2*K/δ)) := by ring
          _ ≤ _ := by simpa only [one_mul] using neg_le_neg h
      _ = δ/(2*K) := by rw [exp_neg,exp_log (by positivity)];field_simp
  change K*(2*exp _) ≤ δ
  calc
    _ ≤ K*(2*(δ/(2*K))) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hexp (by norm_num)) (by linarith)
    _ = δ := by field_simp

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
