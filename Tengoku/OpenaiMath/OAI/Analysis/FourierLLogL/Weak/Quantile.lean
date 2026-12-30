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
/--
@isnad1 id=measurab.0h2v.s5.bb70f8bfff4f from=translated src=- shape=cc41fe80 vocab=e086295e
-/
lemma cloud_meas (f : Torus → ℂ) (s : ℝ) : MeasurableSet (cloudSet f s) :=
    measurableSet_lt measurable_const (measurable_symmetricMaximal f)

/--
@isnad1 id=iff.1h3v.s5.493d27541ce8 from=translated src=- shape=2e8d9098 vocab=4518eb4c
-/
lemma cloudy (f : Torus → ℂ) {s : ℝ} (hs : 0 ≤ s) (x : Torus) :
    x ∈ cloudSet f s ↔ ∃ N, s < ‖symmetricPartialSum f N x‖ := by
  change _ < ⨆ N, ENNReal.ofReal ‖symmetricPartialSum f N x‖ ↔ _
  rw [lt_iSup_iff]
  simp only [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs]

end Weak
end FourierLLogL

end OAI
