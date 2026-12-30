import Tengoku.Nlalib.NLAlib.ForMathlib.Analysis.Complex.HirschmanKernel
import Tengoku.Seed.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# The explicit Hirschman probability measure

The measure is the Lebesgue measure with the displayed density, not an
unspecified boundary distribution. Its Bochner integrals are exactly the
weighted integrals in Sutter--Berta--Tomamichel, arXiv:1604.03023v3 (30).
-/

noncomputable section
open MeasureTheory Set
namespace Real

/-- The actual probability distribution with the exact interior
Stein--Hirschman density, for parameters strictly between zero and one.-/
def hirschmanMeasure (r : ℝ) : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal (hirschmanDensity r t))

/-- The explicit density defines a probability measure, with its mass
computed by its proved antiderivative.
atlas: multivariate-araki-lieb-thirring (partial)
@isnad1 id=isprobab.1h1v.s4.6f1f9d2a4027 from=translated src=- shape=13933531 vocab=73805e71
-/
theorem isProbabilityMeasure_hirschmanMeasure {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (hirschmanMeasure r) := by
  constructor
  rw [hirschmanMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_hirschmanDensity hr)
      (ae_of_all _ (fun t => (hirschmanDensity_pos hr t).le)), integral_hirschmanDensity hr]
  norm_num

end Real
