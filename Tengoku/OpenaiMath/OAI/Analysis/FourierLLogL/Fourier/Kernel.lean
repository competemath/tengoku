import Tengoku.OpenaiMath.OAI.Analysis.FourierLLogL.Fourier.Kappa
/-! # Hilbert kernel comparison -/

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Period
noncomputable section

def kernel (δ t : ℝ) : ℝ := ∫ r in Ico δ 1, kappa (t/r) / r^2

lemma kernel_measurable (δ) : Measurable (kernel δ) := by
  refine StronglyMeasurable.measurable ?_
  unfold kernel
  refine StronglyMeasurable.integral_prod_right (Measurable.stronglyMeasurable ?_)
  exact (kappa_cont.measurable.comp
    (measurable_fst.div measurable_snd)).div (measurable_snd.pow_const 2)

lemma kernel_neg (δ t : ℝ) : kernel δ (-t) = - kernel δ t := by
  unfold kernel
  simp_rw [neg_div, kappa_neg, neg_div, integral_neg]

end
end FourierLLogL.Period

end OAI
