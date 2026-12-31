import Tengoku.OpenaiMath.OAI.Analysis.FourierLLogL.Fourier.Translate
import Tengoku.OpenaiMath.OAI.Analysis.FourierLLogL.Fourier.Kernel
import Tengoku.OpenaiMath.OAI.Analysis.FourierLLogL.Fourier.Affine

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Period
noncomputable section

def scales : Set ℝ := Ico (1/2) 1

def averageH (F : ℝ → ℂ) (x : ℝ) (J : ℕ) :=
  ∫ s in scales, (1/s^2) • ∫ a in origins, shift F a s J x

def convK (F : ℝ → ℂ) (x : ℝ) (J : ℕ) :=
  ∫ t in window, kernel (side J) t • F (x-t)

/--
@isnad1 id=integrab.2h5v.s7.f5d9f098abff from=translated src=- shape=1646230f vocab=ef654439
-/
lemma seg_integral_slices (a b : ℝ) (h : ℝ → ℝ → ℂ) (A : Set ℝ)
    (hm : Measurable (uncurry h)) (B : ℝ)
    (hb : ∀ s ∈ Ico a b, ∀ y, ‖h s y‖ ≤ B) [IsFiniteMeasure (volume.restrict A)] :
    IntegrableOn (fun s => ∫ y in A, h s y) (Ico a b) := by
  refine seg_integrable _ hm.stronglyMeasurable.integral_prod_right.measurable
    (∫ _ in A, B) _ _ (fun s hs => ?_)
  apply (norm_integral_le_integral_norm _).trans
  have hm' : Measurable (h s) := hm.comp (measurable_const.prodMk measurable_id)
  exact integral_mono (Integrable.of_bound hm'.aestronglyMeasurable B
    (ae_of_all _ (hb _ hs))).norm (integrable_const _) (hb _ hs)

/--
@isnad1 id=measurab.4h6v.s6.ba9aad91fb93 from=translated src=- shape=7287e5f2 vocab=6878897d
-/
lemma measurable_layer {X : Type*} [MeasurableSpace X] {F : ℝ → ℂ} (hf : Measurable F)
    {A R O : X → ℝ} (hA : Measurable A) (hR : Measurable R) (hO : Measurable O) (n) :
    Measurable fun y => haarLayer F (A y) (R y) n (O y) :=
  Finset.measurable_sum _ fun _ _ =>
    measurable_jump_comp hf (hA.add (measurable_const.mul (hR.mul measurable_const)))
      (hR.mul measurable_const) hO

def portion (a b t : ℝ) : ℝ := ∫ r in Ico a b, kappa (t/r) / r^2

def maxConvK (ρ : ℝ → ℝ) (J : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ u : ℤ, ENNReal.ofReal ‖convK (modρ ρ u) x J‖

/--
@isnad1 id=measurab.1h2v.s4.7036641d50fe from=translated src=- shape=450d7e6b vocab=5d8facde
-/
lemma measurable_maxConvK {ρ : ℝ → ℝ} (hρ : Measurable ρ) (J : ℕ) :
    Measurable (maxConvK ρ J) := by
  refine Measurable.iSup fun n => Measurable.ennreal_ofReal
    (Measurable.norm (show Measurable (fun x => convK (modρ ρ n) x J) from ?_))
  unfold convK
  apply StronglyMeasurable.measurable
  exact StronglyMeasurable.integral_prod_right (Measurable.stronglyMeasurable
    (((kernel_measurable _).comp measurable_snd).smul
      ((measurable_mod hρ _).comp (measurable_fst.sub measurable_snd))))

end
end FourierLLogL.Period

end OAI
