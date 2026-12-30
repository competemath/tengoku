import Tengoku.Nlalib.NLAlib.ForMathlib.Analysis.Complex.CubicalCauchy
import Tengoku.Nlalib.NLAlib.ForMathlib.MeasureTheory.CurveIntegralFubini

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-! # Finite contour algebra and compact-support interchange

Algebraic operations on scalar forms and interchange with a finite compactly
supported measure for an actual finite chain of native C1 paths.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Finset MeasureTheory
open scoped unitInterval
namespace Complex

/-- Actual contour integration depends only on the integrand values along
its active continuous edges.
@isnad1 id=eq.1h4v.s10.b6084733a4e1 from=translated src=- shape=83d32ed3 vocab=94dcd3bb
-/
theorem cubicalCurveIntegral_congr {Ω : Set ℂ} (Γ : Cubical.OneChain Ω)
    {g h : ℂ → ℂ} (he : ∀ γ ∈ Γ.support, ∀ r, g (γ r : ℂ) = h (γ r : ℂ)) :
    cubicalCurveIntegral g Γ = cubicalCurveIntegral h Γ := by
  unfold cubicalCurveIntegral
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  apply sum_congr rfl
  intro γ hγ
  congr 1
  rw [curveIntegral_def, curveIntegral_def]
  apply intervalIntegral.integral_congr
  intro r hr
  have hr' : r ∈ Icc (0 : ℝ) 1 := by simpa only [Set.uIcc_of_le zero_le_one] using hr
  simp only [curveIntegralFun_def, (cubicalPath γ).extend_apply hr']
  rw [show g ((cubicalPath γ) ⟨r, hr'⟩) = h ((cubicalPath γ) ⟨r, hr'⟩) from he γ hγ ⟨r, hr'⟩]

/-- Scalar multiplication of the integrand commutes with actual finite
contour integration, even without a regularity assumption.
@isnad1 id=eq.0h4v.s9.33ee62f79725 from=translated src=- shape=dcadfbb0 vocab=6625ca65
-/
theorem cubicalCurveIntegral_const_mul {Ω : Set ℂ}
    (Γ : Cubical.OneChain Ω) (c : ℂ) (g : ℂ → ℂ) :
    cubicalCurveIntegral (fun z => c * g z) Γ = c * cubicalCurveIntegral g Γ := by
  have hpath (γ : C(I, Ω)) :
      curveIntegral (fun z => (c * g z) • ContinuousLinearMap.id ℂ ℂ) (cubicalPath γ) =
        c * curveIntegral (fun z => g z • ContinuousLinearMap.id ℂ ℂ) (cubicalPath γ) := by
    have he : (fun z => (c * g z) • ContinuousLinearMap.id ℂ ℂ) =
        fun z => c • (g z • ContinuousLinearMap.id ℂ ℂ) := by
      funext z
      exact mul_smul c (g z) (ContinuousLinearMap.id ℂ ℂ)
    rw [he, curveIntegral_fun_smul]
    rfl
  unfold cubicalCurveIntegral
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, hpath, mul_sum]
  apply sum_congr rfl
  intro γ _
  simp only [zsmul_eq_mul]
  ring

/-- Subtraction of scalar integrands commutes with actual finite contour
integration whenever the two forms are integrable on every active edge.
@isnad1 id=eq.2h4v.s11.59695e8f081d from=translated src=- shape=2e7feb02 vocab=71ebdbed
-/
theorem cubicalCurveIntegral_sub {Ω : Set ℂ} (Γ : Cubical.OneChain Ω)
    (g h : ℂ → ℂ)
    (hg : ∀ γ ∈ Γ.support, CurveIntegrable
      (fun z => g z • ContinuousLinearMap.id ℂ ℂ) (cubicalPath γ))
    (hh : ∀ γ ∈ Γ.support, CurveIntegrable
      (fun z => h z • ContinuousLinearMap.id ℂ ℂ) (cubicalPath γ)) :
    cubicalCurveIntegral (fun z => g z - h z) Γ =
      cubicalCurveIntegral g Γ - cubicalCurveIntegral h Γ := by
  unfold cubicalCurveIntegral
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro γ hγ
  have he : (fun z => (g z - h z) • ContinuousLinearMap.id ℂ ℂ) =
      fun z => g z • ContinuousLinearMap.id ℂ ℂ - h z • ContinuousLinearMap.id ℂ ℂ := by
    funext z
    exact sub_smul (g z) (h z) (ContinuousLinearMap.id ℂ ℂ)
  rw [he, curveIntegral_fun_sub (hg γ hγ) (hh γ hγ)]
  exact smul_sub (Γ γ) _ _

/-- Finite sums of integrable scalar forms commute with actual finite
contour integration.
@isnad1 id=eq.1h4v.s10.a706eb780e85 from=translated src=- shape=2a1c97b2 vocab=fc9c24de
-/
theorem cubicalCurveIntegral_sum {Ω : Set ℂ} {ι : Type*} [Fintype ι]
    (Γ : Cubical.OneChain Ω) (g : ι → ℂ → ℂ)
    (hg : ∀ γ ∈ Γ.support, ∀ i, CurveIntegrable
      (fun z => g i z • ContinuousLinearMap.id ℂ ℂ) (cubicalPath γ)) :
    cubicalCurveIntegral (fun z => ∑ i, g i z) Γ = ∑ i, cubicalCurveIntegral (g i) Γ := by
  have hpath (γ : C(I, Ω)) (hγ : γ ∈ Γ.support) :
      curveIntegral (fun z => (∑ i, g i z) • ContinuousLinearMap.id ℂ ℂ) (cubicalPath γ) =
        ∑ i, curveIntegral (fun z => g i z • ContinuousLinearMap.id ℂ ℂ) (cubicalPath γ) := by
    have he : curveIntegralFun
        (fun z => (∑ i, g i z) • ContinuousLinearMap.id ℂ ℂ) (cubicalPath γ) =
        fun r => ∑ i, curveIntegralFun
          (fun z => g i z • ContinuousLinearMap.id ℂ ℂ) (cubicalPath γ) r := by
      funext r
      simp only [curveIntegralFun_def, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, sum_mul]
    simp only [curveIntegral_def]
    rw [he, intervalIntegral.integral_finsetSum (fun i _ => hg γ hγ i)]
  unfold cubicalCurveIntegral
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  calc
    _ = ∑ γ ∈ Γ.support, ∑ i, Γ γ • curveIntegral
        (fun z => g i z • ContinuousLinearMap.id ℂ ℂ) (cubicalPath γ) := by
      apply sum_congr rfl
      intro γ hγ
      rw [hpath γ hγ, smul_sum]
    _ = _ := sum_comm

end Complex
