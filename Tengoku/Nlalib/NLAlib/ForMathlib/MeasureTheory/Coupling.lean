import Tengoku.Seed.MeasureTheory.Integral.Bochner.Basic
import Tengoku.Seed.Probability.Kernel.Composition.MeasureComp

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-! # Couplings with prescribed marginals

Actual measures on a product, their marginals, measurable pushforwards, and
Markov-kernel constructions. These are the primal objects used in transport
bounds, independently of any duality theorem.
-/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory.Measure

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [MeasurableSpace δ]

/-- A product-space measure has the specified first and second marginals.-/
def IsCoupling (π : Measure (α × β)) (μ : Measure α) (ν : Measure β) : Prop :=
  π.fst = μ ∧ π.snd = ν

namespace IsCoupling

variable {π : Measure (α × β)} {μ : Measure α} {ν : Measure β}

/--
@isnad1 id=eq.1h5v.s6.8c5e574a0830 from=translated src=- shape=226ae948 vocab=8c9fee62
-/
theorem mass_eq (h : π.IsCoupling μ ν) : μ Set.univ = ν Set.univ := by
  rw [← h.1, ← h.2, fst_univ, snd_univ]

/--
@isnad1 id=measurep.1h5v.s5.7692b390551d from=translated src=- shape=b669d9b2 vocab=186a2ad5
-/
theorem measurePreserving_fst (h : π.IsCoupling μ ν) :
    MeasurePreserving Prod.fst π μ := ⟨measurable_fst, h.1⟩

/--
@isnad1 id=measurep.1h5v.s5.b5cc88bc9a6e from=translated src=- shape=358b3ca4 vocab=7db581dc
-/
theorem measurePreserving_snd (h : π.IsCoupling μ ν) :
    MeasurePreserving Prod.snd π ν := ⟨measurable_snd, h.2⟩

/--
@isnad1 id=isprobab.1h5v.s5.db9ba763d797 from=translated src=- shape=1a345e62 vocab=89559972
-/
theorem isProbabilityMeasure (h : π.IsCoupling μ ν) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure π where
  measure_univ := by rw [← fst_univ, h.1, measure_univ]

/--
@isnad1 id=iscoupli.1h5v.s6.e37593c3adbe from=translated src=- shape=12923528 vocab=9c716570
-/
theorem swap (h : π.IsCoupling μ ν) : (π.map Prod.swap).IsCoupling ν μ := by
  simpa [IsCoupling] using And.intro h.2 h.1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/--
@isnad1 id=eq.2h7v.s6.19076fc9fd98 from=translated src=- shape=cef0b362 vocab=9661a0af
-/
theorem integral_fst (h : π.IsCoupling μ ν) {f : α → E}
    (hf : AEStronglyMeasurable f μ) : ∫ p, f p.1 ∂π = ∫ x, f x ∂μ := by
  have hf' : AEStronglyMeasurable f (π.map Prod.fst) := by
    change AEStronglyMeasurable f π.fst
    rw [h.1]
    exact hf
  rw [← integral_map measurable_fst.aemeasurable hf']
  exact congrArg (fun m => ∫ x, f x ∂m) h.1

/--
@isnad1 id=eq.2h7v.s6.c7494cee3b17 from=translated src=- shape=febeb993 vocab=5503954a
-/
theorem integral_snd (h : π.IsCoupling μ ν) {f : β → E}
    (hf : AEStronglyMeasurable f ν) : ∫ p, f p.2 ∂π = ∫ x, f x ∂ν := by
  have hf' : AEStronglyMeasurable f (π.map Prod.snd) := by
    change AEStronglyMeasurable f π.snd
    rw [h.2]
    exact hf
  rw [← integral_map measurable_snd.aemeasurable hf']
  exact congrArg (fun m => ∫ x, f x ∂m) h.2

end IsCoupling

/-- Independent probability laws give a coupling by their actual product measure.
@isnad1 id=iscoupli.0h4v.s5.d5ed7cc7b1d1 from=translated src=- shape=ca30f70f vocab=64244ae0
-/
theorem isCoupling_prod (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : (μ.prod ν).IsCoupling μ ν :=
  ⟨fst_prod, snd_prod⟩

/-- Pushing a measure through the diagonal gives its identity coupling.
@isnad1 id=iscoupli.0h2v.s5.fbee354356ac from=translated src=- shape=446fd329 vocab=0891d19e
-/
theorem isCoupling_map_diag (μ : Measure α) :
    (μ.map (fun x => (x, x))).IsCoupling μ μ := by
  constructor
  · rw [fst_map_prodMk (X := fun x : α => x) (Y := fun x : α => x)
      (μ := μ) measurable_id]
    exact Measure.map_id
    first
      | (all_goals grind; done)
      | (all_goals simp_all; done)
      | (all_goals aesop; done)
      | (all_goals omega; done)
      | (all_goals norm_num; done)
      | (all_goals positivity; done)
      | (all_goals linarith; done)
      | (all_goals decide; done)
      | (all_goals tauto; done)
  · rw [snd_map_prodMk (X := fun x : α => x) (Y := fun x : α => x)
      (μ := μ) measurable_id]
    exact Measure.map_id
    first
      | (all_goals grind; done)
      | (all_goals simp_all; done)
      | (all_goals aesop; done)
      | (all_goals omega; done)
      | (all_goals norm_num; done)
      | (all_goals positivity; done)
      | (all_goals linarith; done)
      | (all_goals decide; done)
      | (all_goals tauto; done)

/-- A Markov transition and its input law give a coupling with the output law.
@isnad1 id=iscoupli.0h4v.s6.13ad60f102c1 from=translated src=- shape=5a41817c vocab=6b6a7a8e
-/
theorem isCoupling_compProd (μ : Measure α) [SFinite μ] (κ : Kernel α β)
    [IsMarkovKernel κ] : (μ ⊗ₘ κ).IsCoupling μ (κ ∘ₘ μ) :=
  ⟨fst_compProd μ κ, snd_compProd μ κ⟩

end MeasureTheory.Measure
