import Tengoku.OpenaiMath.OAI.Analysis.FourierLLogL.Weak.Layers

noncomputable section
open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology

namespace OAI

namespace FourierLLogL
def cloudSet (f : Torus → ℂ) (th : ℝ) :=
    {x : Torus | ENNReal.ofReal th < symmetricMaximal f x}

namespace Weak
open Real
open scoped Classical
variable {f : Torus → ℂ}
lemma cloud_meas (f : Torus → ℂ) (s : ℝ) : MeasurableSet (cloudSet f s) :=
    measurableSet_lt measurable_const (measurable_symmetricMaximal f)

lemma cloudy (f : Torus → ℂ) {s : ℝ} (hs : 0 ≤ s) (x : Torus) :
    x ∈ cloudSet f s ↔ ∃ N, s < ‖symmetricPartialSum f N x‖ := by
  change _ < ⨆ N, ENNReal.ofReal ‖symmetricPartialSum f N x‖ ↔ _
  rw [lt_iSup_iff]
  simp only [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs]

end Weak
end FourierLLogL

end OAI
