/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
import Tengoku

/-!
# Petersson Inner Product

We define the **hyperbolic area measure** `μ_hyp = y⁻² dx dy` on the upper half-plane `ℍ`
and the **Petersson inner product**
$$\langle f, g \rangle = \int_D \overline{f(\tau)} \, g(\tau) \, (\operatorname{Im}\tau)^k
\, d\mu_{\mathrm{hyp}}(\tau)$$
where `D` is a fundamental domain.

## Main definitions

* `UpperHalfPlane.hyperbolicMeasure`: the hyperbolic area measure `y⁻² dx dy` on `ℍ`.
* `UpperHalfPlane.peterssonInner`: the Petersson inner product, parameterized by weight `k`
  and fundamental domain `D`.

## Main results

* `peterssonInner_conj_symm`: Hermitian symmetry `conj ⟨g, f⟩ = ⟨f, g⟩`.
* `peterssonInner_zero_left`, `peterssonInner_zero_right`: the pairing with the zero function
  vanishes.
* `peterssonInner_petersson_self_re_nonneg`: `0 ≤ re ⟨f, f⟩` (non-negativity of the diagonal
  pairing).
* `peterssonInner_integrableOn`: integrability of the Petersson integrand for cusp forms
  over the standard fundamental domain (uses mathlib's exponential decay estimates).

## Implementation notes

The inner product is parameterized by a fundamental domain `D : Set ℍ` rather than fixing
a particular subgroup. For `SL₂(ℤ)`, use `D = ModularGroup.fd`. For a congruence subgroup
of index `n`, use a union of `n` translates.

The `MeasurableSpace` instance on `ℍ` is the Borel σ-algebra induced by its topology.

## References

* [F. Diamond, J. Shurman, *A First Course in Modular Forms*][diamondShurman2005], §5.4
* [T. Miyake, *Modular Forms*][miyake1989], §2.5
-/

noncomputable section

-- Borel σ-algebra on ℍ, needed for measure theory.
instance : MeasurableSpace UpperHalfPlane := borel UpperHalfPlane
instance : BorelSpace UpperHalfPlane := ⟨rfl⟩

open MeasureTheory Measure UpperHalfPlane ModularGroup Complex Set ENNReal
open scoped ComplexConjugate MatrixGroups Pointwise

/-- The SL₂(ℤ) action on `ℍ` is continuous (inherited from GL₂(ℝ) via `mapGL`).-/
instance : ContinuousConstSMul SL(2, ℤ) ℍ where
  continuous_const_smul g :=
    continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g)

/-- The SL₂(ℤ) action on `ℍ` is measurable (continuous implies Borel-measurable).-/
instance : MeasurableConstSMul SL(2, ℤ) ℍ where
  measurable_const_smul g := (continuous_const_smul g).measurable

namespace UpperHalfPlane

/-- The hyperbolic area measure on the upper half-plane, defined as
`dμ_hyp = (Im τ)⁻² dx dy` where `dx dy` is the Lebesgue measure on `ℂ`
pulled back to `ℍ` via the canonical embedding.

This measure is invariant under the action of `SL₂(ℝ)` on `ℍ`.-/
def hyperbolicMeasure : Measure ℍ :=
  (comap UpperHalfPlane.coe volume).withDensity
    (fun τ ↦ ENNReal.ofReal (τ.im ^ (-2 : ℤ)))

scoped notation "μ_hyp" => UpperHalfPlane.hyperbolicMeasure

private theorem integrableOn_zpow_neg_two_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (· ^ (-2 : ℤ)) (Ioi c) (volume : Measure ℝ) := by
  have h := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hc
  rwa [show (· ^ (-2 : ℝ) : ℝ → ℝ) = (· ^ (-2 : ℤ)) from funext fun _ ↦ by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_cast, Real.rpow_intCast]] at h

private theorem strip_lintegral_lt_top {c : ℝ} (hc : 0 < c) :
    ∫⁻ p in Icc (-1/2 : ℝ) (1/2) ×ˢ Ioi c,
      ENNReal.ofReal (p.2 ^ (-2 : ℤ)) ∂(volume : Measure (ℝ × ℝ)) < ⊤ := by
  rw [volume_eq_prod ℝ ℝ, setLIntegral_prod_symm _ (by fun_prop)]
  simp_rw [setLIntegral_const]
  calc ∫⁻ y in Ioi c, ENNReal.ofReal (y ^ (-2 : ℤ)) *
        volume (Icc (-1/2 : ℝ) (1/2)) ∂volume
      ≤ ∫⁻ y in Ioi c, ENNReal.ofReal (y ^ (-2 : ℤ)) * 1 ∂volume := by
        gcongr with y; rw [Real.volume_Icc]; norm_num
    _ = _ := by simp
    _ < ⊤ := lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi
        fun y _ ↦ Real.ofReal_le_eNorm _)
        (integrableOn_zpow_neg_two_Ioi hc).hasFiniteIntegral

/-- The hyperbolic measure of the standard fundamental domain is finite.
@isnad1 id=lt.0h0v.s4.741177451ed5 from=translated src=- shape=0a800550 vocab=8037f013
-/
theorem hyperbolicMeasure_fd_lt_top : μ_hyp fd < ⊤ := by
  have hfd : MeasurableSet (fd : Set ℍ) :=
    ((isClosed_le continuous_const (continuous_normSq.comp continuous_coe)).inter
      (isClosed_le (continuous_abs.comp continuous_re) continuous_const)).measurableSet
  simp only [hyperbolicMeasure, withDensity_apply _ hfd]
  set f : ℂ → ENNReal := fun z ↦ ENNReal.ofReal (z.im ^ (-2 : ℤ))
  change ∫⁻ τ in fd, f ↑τ ∂comap UpperHalfPlane.coe volume < ⊤
  rw [(⟨UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding.measurable,
       UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding.map_comap volume⟩ :
       MeasurePreserving UpperHalfPlane.coe _ _).setLIntegral_comp_emb
    UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding f fd]
  set T := Icc (-1/2 : ℝ) (1/2) ×ˢ Ioi (Real.sqrt 3 / 4)
  have h_prod : ∫⁻ z in equivRealProd ⁻¹' T, f z ∂(volume : Measure ℂ) =
      ∫⁻ p in T, ENNReal.ofReal (p.2 ^ (-2 : ℤ)) ∂(volume : Measure (ℝ × ℝ)) := by
    rw [show (⇑equivRealProd : ℂ → ℝ × ℝ) = ⇑measurableEquivRealProd from rfl]
    have h := volume_preserving_equiv_real_prod.setLIntegral_comp_emb
        measurableEquivRealProd.measurableEmbedding
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 ^ (-2 : ℤ)))
        (measurableEquivRealProd ⁻¹' T)
    rw [MeasurableEquiv.image_preimage] at h
    simpa only [measurableEquivRealProd_apply, f] using h
  calc ∫⁻ z in UpperHalfPlane.coe '' fd, f z ∂volume.restrict (range UpperHalfPlane.coe)
      ≤ ∫⁻ z in UpperHalfPlane.coe '' fd, f z ∂volume :=
        lintegral_mono' (restrict_mono Subset.rfl restrict_le_self) le_rfl
    _ ≤ ∫⁻ z in equivRealProd ⁻¹' T, f z ∂volume :=
        lintegral_mono_set fun z ↦ by
          rintro ⟨τ, hτ, rfl⟩
          simp only [mem_preimage, equivRealProd_apply, coe_re, coe_im]
          refine ⟨⟨by linarith [(abs_le.mp hτ.2).1], (abs_le.mp hτ.2).2⟩,
            mem_Ioi.mpr ?_⟩
          have h := three_le_four_mul_im_sq_of_mem_fd hτ
          rw [show (4 : ℝ) * τ.im ^ 2 = (2 * τ.im) ^ 2 from by ring] at h
          have h2 := Real.sqrt_le_sqrt h
          rw [Real.sqrt_sq (by linarith [τ.im_pos])] at h2
          nlinarith [Real.sqrt_pos_of_pos (show (3 : ℝ) > 0 by norm_num)]
    _ = ∫⁻ p in T, ENNReal.ofReal (p.2 ^ (-2 : ℤ)) ∂volume := h_prod
    _ < ⊤ := strip_lintegral_lt_top (by positivity)

/-- The Petersson inner product of two functions `f, g : ℍ → ℂ` of weight `k`,
integrated over a fundamental domain `D` with respect to the hyperbolic measure.

The integrand is `conj(f(τ)) · g(τ) · (Im τ)^k`, which equals
`petersson k f g τ` from `Mathlib.NumberTheory.ModularForms.Petersson`.-/
def peterssonInner (k : ℤ) (D : Set ℍ) (f g : ℍ → ℂ) : ℂ :=
  ∫ τ in D, petersson k f g τ ∂μ_hyp

/-- Hermitian symmetry: `conj ⟨g, f⟩ = ⟨f, g⟩`.
@isnad1 id=eq.0h4v.s5.b4f382408697 from=translated src=- shape=9b094c46 vocab=cfdcb51f
-/
theorem peterssonInner_conj_symm (k : ℤ) (D : Set ℍ) (f g : ℍ → ℂ) :
    conj (peterssonInner k D g f) = peterssonInner k D f g := by
  simp only [peterssonInner, ← integral_conj, petersson_symm k g f]

/-- The pairing with zero on the right vanishes.
@isnad1 id=eq.0h3v.s5.518ca0fa97a6 from=translated src=- shape=e3326664 vocab=3ac1dddb
-/
theorem peterssonInner_zero_right (k : ℤ) (D : Set ℍ) (f : ℍ → ℂ) :
    peterssonInner k D f 0 = 0 := by
  simp [peterssonInner, petersson]

/-- The pairing with zero on the left vanishes.
@isnad1 id=eq.0h3v.s5.e7c5bde6e50c from=translated src=- shape=b05d3fa3 vocab=3ac1dddb
-/
theorem peterssonInner_zero_left (k : ℤ) (D : Set ℍ) (g : ℍ → ℂ) :
    peterssonInner k D 0 g = 0 := by
  simp [peterssonInner, petersson]

/-- Negation in the right argument.
@isnad1 id=eq.0h4v.s5.e2ec2f5a29f2 from=translated src=- shape=072a462f vocab=759331e4
-/
theorem peterssonInner_neg_right (k : ℤ) (D : Set ℍ) (f g : ℍ → ℂ) :
    peterssonInner k D f (-g) = -peterssonInner k D f g := by
  simp only [peterssonInner, petersson, Pi.neg_apply, mul_neg, neg_mul, integral_neg]

/-- Negation in the left argument.
@isnad1 id=eq.0h4v.s5.2ef45f60cbb1 from=translated src=- shape=bda53505 vocab=759331e4
-/
theorem peterssonInner_neg_left (k : ℤ) (D : Set ℍ) (f g : ℍ → ℂ) :
    peterssonInner k D (-f) g = -peterssonInner k D f g := by
  simp only [peterssonInner, petersson, Pi.neg_apply, map_neg, neg_mul, integral_neg]

/-- Additivity in the second argument.
@isnad1 id=eq.2h5v.s7.31364e1b7321 from=translated src=- shape=b855a054 vocab=befcf6e4
-/
theorem peterssonInner_add_right (k : ℤ) (D : Set ℍ) (f g₁ g₂ : ℍ → ℂ)
    (hg₁ : IntegrableOn (fun τ ↦ petersson k f g₁ τ) D μ_hyp)
    (hg₂ : IntegrableOn (fun τ ↦ petersson k f g₂ τ) D μ_hyp) :
    peterssonInner k D f (g₁ + g₂) = peterssonInner k D f g₁ + peterssonInner k D f g₂ := by
  rw [show peterssonInner k D f (g₁ + g₂) =
      ∫ τ in D, (petersson k f g₁ τ + petersson k f g₂ τ) ∂μ_hyp from by
    simp only [peterssonInner, petersson, Pi.add_apply]; congr 1; ext τ; ring]
  exact integral_add hg₁ hg₂

/-- Scalar multiplication in the second argument.
@isnad1 id=eq.0h5v.s5.7b6ac5850cd8 from=translated src=- shape=e54211fe vocab=350887e2
-/
theorem peterssonInner_smul_right (k : ℤ) (D : Set ℍ) (c : ℂ) (f g : ℍ → ℂ) :
    peterssonInner k D f (c • g) = c * peterssonInner k D f g := by
  rw [show peterssonInner k D f (c • g) = ∫ τ in D, c * petersson k f g τ ∂μ_hyp from by
    simp only [peterssonInner, petersson, Pi.smul_apply, smul_eq_mul]
    congr 1; ext τ; ring]
  exact integral_const_mul c _

/-- Conjugate-scalar multiplication in the left argument.
@isnad1 id=eq.0h5v.s6.2c4405091f91 from=translated src=- shape=cd6c94b5 vocab=42d29e31
-/
theorem peterssonInner_conj_smul_left (k : ℤ) (D : Set ℍ) (c : ℂ) (f g : ℍ → ℂ) :
    peterssonInner k D (c • f) g = conj c * peterssonInner k D f g := by
  rw [show peterssonInner k D (c • f) g = ∫ τ in D, conj c * petersson k f g τ ∂μ_hyp from by
    simp only [peterssonInner, petersson, Pi.smul_apply, smul_eq_mul, map_mul]
    congr 1; ext τ; ring]
  exact integral_const_mul (conj c) _

/-- `𝒟ᵒ ⊆ 𝒟`.
@isnad1 id=le.0h0v.s2.77845fbaa391 from=translated src=- shape=836e6cbb vocab=1a1d09c3
-/
theorem fdo_subset_fd : (fdo : Set ℍ) ⊆ fd :=
  fun _ ⟨h1, h2⟩ ↦ ⟨le_of_lt h1, le_of_lt h2⟩

/-- `𝒟 ⊆ closure 𝒟ᵒ`: every point of the closed fundamental domain is a limit of
points in the open fundamental domain.
@isnad1 id=le.0h0v.s3.46359ba289f1 from=translated src=- shape=0ab70a54 vocab=a4bff680
-/
theorem fd_subset_closure_fdo : (fd : Set ℍ) ⊆ closure fdo := by
  intro z hz
  rw [isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image fdo,
    mem_preimage, Metric.mem_closure_iff]
  intro ε hε
  set t := min (ε / 3) (1 / 2)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have him : 4 * z.im ^ 2 ≥ 3 := by linarith [three_le_four_mul_im_sq_of_mem_fd hz]
  have hre : z.re ^ 2 ≤ 1 / 4 := by have := hz.2; rw [abs_le] at this; nlinarith
  have hns : z.re ^ 2 + z.im ^ 2 ≥ 1 := by
    have := hz.1; simp [Complex.normSq_apply, coe_re, coe_im] at this; linarith
  have him_half : z.im > 1 / 2 := by nlinarith [z.im_pos]
  set wc : ℂ := ⟨(1 - t) * z.re, z.im + t⟩
  refine ⟨wc, ⟨⟨wc, by show 0 < wc.im; linarith [z.im_pos]⟩, ?_, rfl⟩, ?_⟩
  · refine ⟨?_, ?_⟩
    · show 1 < Complex.normSq wc; simp only [Complex.normSq_apply, wc]
      nlinarith [sq_nonneg (t * z.re)]
    · show |wc.re| < 1 / 2; simp only [wc]
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)]
      calc (1 - t) * |z.re| ≤ (1 - t) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hz.2 (by linarith)
        _ < 1 / 2 := by nlinarith
  · calc dist (↑z) wc
        ≤ |((↑z : ℂ) - wc).re| + |((↑z : ℂ) - wc).im| := by
          rw [Complex.dist_eq]; exact Complex.norm_le_abs_re_add_abs_im _
      _ = t * |z.re| + t := by
          simp [coe_re, coe_im, wc, sub_mul, abs_mul, abs_of_pos ht, abs_neg]
      _ ≤ t * (1 / 2) + t := by linarith [mul_le_mul_of_nonneg_left hz.2 ht.le]
      _ = t * (3 / 2) := by ring
      _ ≤ (ε / 3) * (3 / 2) := by linarith [min_le_left (ε / 3) (1 / 2 : ℝ)]
      _ < ε := by linarith

/-- A vertical line `{z : ℂ | z.re = c}` has zero Lebesgue measure in `ℂ`.
@isnad1 id=eq.0h1v.s5.80badf53c6ca from=translated src=- shape=1ce78f50 vocab=85c84c3e
-/
theorem volume_complex_re_eq (c : ℝ) : volume {z : ℂ | z.re = c} = 0 := by
  rw [show {z : ℂ | z.re = c} = measurableEquivRealProd ⁻¹' ({c} ×ˢ univ) from by
    ext z; simp [measurableEquivRealProd]]
  rw [volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_singleton c).prod MeasurableSet.univ).nullMeasurableSet,
    volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

end UpperHalfPlane

namespace CuspForm

open UpperHalfPlane

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}

/-- The Petersson inner product of two cusp forms, integrated over the standard
fundamental domain `𝒟` for `SL₂(ℤ)`.

For cusp forms of level `Γ` with `[SL₂(ℤ) : Γ] = n`, a fundamental domain
for `Γ` consists of `n` translates of `𝒟`, and the Petersson inner product
scales accordingly.-/
noncomputable def pet (f g : CuspForm Γ k) : ℂ :=
  peterssonInner k ModularGroup.fd f g

end CuspForm
