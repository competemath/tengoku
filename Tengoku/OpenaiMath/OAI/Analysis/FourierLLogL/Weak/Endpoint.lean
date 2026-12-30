import Tengoku.OpenaiMath.OAI.Analysis.FourierLLogL.Weak.Signed

noncomputable section
open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology

namespace OAI

namespace FourierLLogL.Weak
open Real
open scoped Classical

def renorm (f : Torus → ℂ) (b : ℝ) := fun x => ((b⁻¹:ℝ):ℂ)*f x

/--
@isnad1 id=eq.1h2v.s5.02f54b84270f from=translated src=- shape=c4a40bdf vocab=472120cc
-/
lemma young_renorm (f : Torus → ℂ) (b : ℝ) (hh : 0 < b) :
    Young (renorm f b)=fun x => priceΦ (‖f x‖/b) := by
  funext x; unfold Young renorm
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hh),←div_eq_inv_mul]
/--
@isnad1 id=eq.1h2v.s5.a31a469af612 from=translated src=- shape=9205ea28 vocab=67bd596b
-/
lemma bill_renorm (f : Torus → ℂ) (b : ℝ) (hh : 0 < b) :
    modBill (renorm f b) 1= modBill f b := by
  rw [mod_unit,show (fun x => Young (renorm f b) x)=_ from young_renorm _ _ hh]; rfl
/--
@isnad1 id=nonempty.1h1v.s3.5794f7e196d1 from=translated src=- shape=5b60c458 vocab=dc0d9880
-/
lemma lux_exists {f : Torus → ℂ} (h : MemLLogL f) : (luxSet f).Nonempty := by
  let T := modBill f 1; let b := max T 1
  have hb : 1 ≤ b := le_max_right _ _
  have hh : 0 < b := by linarith
  refine ⟨b, hh,?_⟩
  let g := renorm f b
  have HG : Integrable (Young g) law := (mem_dilate _ h).2
  rw [← bill_renorm f b hh,mod_unit]
  apply le_trans (b:=∫ x,b⁻¹*Young f x ∂law)
  · apply integral_mono HG ((show Integrable (Young f) law from h.2).const_mul _)
    rw [← show (fun x => Young (renorm f b) x)=Young g from rfl]
    intro x
    change Young (renorm f b) x ≤ _
    rw [young_renorm _ _ hh]
    let t := ‖f x‖
    have HT : 0 ≤ t := norm_nonneg _
    have hv : t/b ≤ t := div_le_self HT hb
    change (t/b)*log (2+t/b) ≤ b⁻¹*(t*log (2+t))
    rw [← mul_assoc,← div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply log_le_log (by positivity); linarith
  · rw [integral_const_mul]
    rw [show (∫ x, Young f x ∂law) = T from (mod_unit f).symm,←div_eq_inv_mul]
    exact (div_le_one hh).mpr (le_max_left _ _)

end FourierLLogL.Weak

end OAI
