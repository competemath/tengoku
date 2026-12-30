import Tengoku.Nlalib.NLAlib.ForMathlib.MeasureTheory.Coupling
import Tengoku.Seed.Topology.MetricSpace.Lipschitz

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-! # Primal one-Wasserstein transport cost

The extended one-Wasserstein distance is the infimum of actual transport costs
over measures with the specified marginals. Explicit couplings therefore give
upper bounds. The Lipschitz integral inequality is proved in the other direction;
it does not assume Kantorovich duality.

These generic foundations support `tensor-chebyshev-kernel-measure` and
`chebyshev-moment-wasserstein`.
-/

noncomputable section
namespace Tengoku.Nlalib end Tengoku.Nlalib open Tengoku.Nlalib 
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Tengoku.Nlalib.NLAlib

variable {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]

/-- Extended one-Wasserstein distance, defined by actual couplings and their
expected metric cost. Incompatible masses give the infimum of an empty set.-/
def wassersteinEDistOne (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ π : Measure (X × X), ⨅ _ : π.IsCoupling μ ν, ∫⁻ p, edist p.1 p.2 ∂π

/--
@isnad1 id=le.1h4v.s6.8637559801d3 from=translated src=- shape=95373f63 vocab=cabb9130
-/
theorem wassersteinEDistOne_le_lintegral {μ ν : Measure X} {π : Measure (X × X)}
    (hπ : π.IsCoupling μ ν) :
    wassersteinEDistOne μ ν ≤ ∫⁻ p, edist p.1 p.2 ∂π :=
  iInf_le_of_le π (iInf_le_of_le hπ le_rfl)

variable [BorelSpace X] [SecondCountableTopology X]

/-- The composition-product measure is an explicit coupling of a law and its
Markov-kernel smoothing.
@isnad1 id=le.0h3v.s6.085bcea9cea9 from=translated src=- shape=edc067ea vocab=0ad20318
-/
theorem wassersteinEDistOne_le_lintegral_compProd (μ : Measure X) [SFinite μ]
    (κ : Kernel X X) [IsMarkovKernel κ] :
    wassersteinEDistOne μ (κ ∘ₘ μ) ≤ ∫⁻ x, ∫⁻ y, edist x y ∂κ x ∂μ := by
  convert wassersteinEDistOne_le_lintegral (Measure.isCoupling_compProd μ κ) using 1
  exact (Measure.lintegral_compProd (measurable_fst.edist measurable_snd)).symm

/-- An almost-everywhere displacement bound on a Markov smoothing bounds the
actual primal distance for every probability input law.
@isnad1 id=le.1h4v.s7.e0554b7ef8a4 from=translated src=- shape=f548e729 vocab=d4b7f548
-/
theorem wassersteinEDistOne_comp_le_of_lintegral_le (μ : Measure X)
    [IsProbabilityMeasure μ] (κ : Kernel X X) [IsMarkovKernel κ] {C : ℝ≥0∞}
    (hC : ∀ᵐ x ∂μ, ∫⁻ y, edist x y ∂κ x ≤ C) :
    wassersteinEDistOne μ (κ ∘ₘ μ) ≤ C := by
  apply (wassersteinEDistOne_le_lintegral_compProd μ κ).trans
  exact (lintegral_mono_ae hC).trans_eq (by simp)

private theorem wassersteinEDistOne_le_swap (μ ν : Measure X) :
    wassersteinEDistOne μ ν ≤ wassersteinEDistOne ν μ := by
  refine le_iInf fun π => le_iInf fun hπ => ?_
  apply (wassersteinEDistOne_le_lintegral hπ.swap).trans
  rw [lintegral_map (measurable_fst.edist measurable_snd) measurable_swap]
  exact le_of_eq (lintegral_congr fun p => edist_comm p.2 p.1)

/--
@isnad1 id=eq.0h3v.s5.6f1201df5d93 from=translated src=- shape=c4860666 vocab=67182940
-/
theorem wassersteinEDistOne_comm (μ ν : Measure X) :
    wassersteinEDistOne μ ν = wassersteinEDistOne ν μ :=
  le_antisymm (wassersteinEDistOne_le_swap μ ν) (wassersteinEDistOne_le_swap ν μ)

omit [BorelSpace X] [SecondCountableTopology X] in
/-- Every integrable real one-Lipschitz observable gives a lower bound on the
primal transport cost. No dual representation is used here.
@isnad1 id=le.3h4v.s7.24f65c4353c9 from=translated src=- shape=fa77455e vocab=3fe37b3b
-/
theorem enorm_integral_sub_le_wassersteinEDistOne {μ ν : Measure X} {f : X → ℝ}
    (hf : LipschitzWith 1 f) (hμ : Integrable f μ) (hν : Integrable f ν) :
    ‖(∫ x, f x ∂μ) - ∫ x, f x ∂ν‖ₑ ≤ wassersteinEDistOne μ ν := by
  refine le_iInf fun π => le_iInf fun hπ => ?_
  have hfst : Integrable (fun p : X × X => f p.1) π :=
    hπ.measurePreserving_fst.integrable_comp_of_integrable hμ
  have hsnd : Integrable (fun p : X × X => f p.2) π :=
    hπ.measurePreserving_snd.integrable_comp_of_integrable hν
  rw [← hπ.integral_fst hμ.aestronglyMeasurable,
    ← hπ.integral_snd hν.aestronglyMeasurable, ← integral_sub hfst hsnd]
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  apply lintegral_mono
  intro p
  simpa only [← eDist_eq_eNorm_sub, ENNReal.coe_one, one_mul] using hf p.1 p.2

end Tengoku.Nlalib.NLAlib
-- Tengoku: root names of this library moved to Tengoku.Nlalib so they do not collide with other libraries (generated)
