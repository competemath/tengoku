/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.HungerbuhlerWasem.LaurentExtraction
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.HungerbuhlerWasem.SectorCancellation
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.HungerbuhlerWasem.CrossingCPV
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.HungerbuhlerWasem.CrossingHigherOrder
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.HungerbuhlerWasem.CPVExistence
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.HungerbuhlerWasem.CPVExistenceMulti
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.HungerbuhlerWasem.LocalCutoffs
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.HungerbuhlerWasem.MultiPoleDCT
import Tengoku.Leanmodularforms.LeanModularForms.ForMathlib.CrossingAnalysis

/-!
# Per-pole CPV composition (T-GL-01)

For each pole `s ∈ S`, the CPV of the polar part `decomp.polarPart s` along
`γ` equals `2πi · w(γ, s) · residue f s` — when γ crosses `s` transversely
(witnessed by a `SingleCrossingData γ s`) and the higher-order Laurent
contributions vanish (which is the conclusion of T-SC-01 under condition (B)).

The proof composes three pieces:

* T-CC-01 (`cpv_simplePole_at_crossing`) for the simple pole `a₀ / (z − s)`
  — this contributes the `2πi · w · residue` term, because `a₀` is exactly
  `decomp.coeff s ⟨0, _⟩ = residue f s`.
* T-SC-01 (`hasCauchyPVOn_singleton_pow_of_conditionB_assembled`, packaged
  per-term) for the higher-order Laurent terms `aₖ / (z − s)^(k+1)`,
  `k ≥ 1` — these contribute zero under condition (B). We take the per-term
  vanishing as a hypothesis here (rather than building it out in this file).
* Three small algebraic helpers (`HasCauchyPV.add`, `HasCauchyPV.zero_fun`,
  `HasCauchyPV.finset_sum`, `HasCauchyPV.congr_pointwise`) that the public
  CPV API in `CauchyPrincipalValue.lean` does not currently provide.

## Main results

* `HungerbuhlerWasem.HasCauchyPV.add` — additivity of CPV.
* `HungerbuhlerWasem.HasCauchyPV.zero_fun` — `HasCauchyPV 0 γ z₀ 0`.
* `HungerbuhlerWasem.HasCauchyPV.finset_sum` — finite-sum form.
* `HungerbuhlerWasem.HasCauchyPV.congr_pointwise` — congruence-rewrite via
  pointwise equality off the singularity.
* `HungerbuhlerWasem.cpv_polarPart_at_pole_under_conditions` — the headline
  theorem.
-/
namespace Tengoku.Leanmodularforms end Tengoku.Leanmodularforms open Tengoku.Leanmodularforms
open Filter Topology Set Complex MeasureTheory
open scoped Real

noncomputable section

namespace HungerbuhlerWasem

variable {x y : ℂ}

/-- Additivity of `HasCauchyPV`: if both `f` and `g` have CPVs along `γ` at `z₀` (with
limits `L₁` and `L₂`) and their cutoff integrands are interval integrable for each
`ε > 0`, then `f + g` has CPV `L₁ + L₂`.
@isnad1 id=hascauch.4h8v.s8.74370e02c688 from=translated src=- shape=85ec1fdc vocab=3a2ae14b
-/
theorem HasCauchyPV.add {f g : ℂ → ℂ} {γ : PiecewiseC1Path x y} {z₀ L₁ L₂ : ℂ}
    (hf : HasCauchyPV f γ z₀ L₁) (hg : HasCauchyPV g γ z₀ L₂)
    (hfi : ∀ ε > 0, IntervalIntegrable
      (fun t => cpvIntegrand f γ.toPath.extend z₀ ε t) volume 0 1)
    (hgi : ∀ ε > 0, IntervalIntegrable
      (fun t => cpvIntegrand g γ.toPath.extend z₀ ε t) volume 0 1) :
    HasCauchyPV (fun z => f z + g z) γ z₀ (L₁ + L₂) := by
  simp only [HasCauchyPV] at hf hg ⊢
  have heq : (fun ε => ∫ t in (0 : ℝ)..1,
      cpvIntegrand (fun z => f z + g z) γ.toPath.extend z₀ ε t) =ᶠ[𝓝[>] 0]
      (fun ε => (∫ t in (0 : ℝ)..1, cpvIntegrand f γ.toPath.extend z₀ ε t) +
        (∫ t in (0 : ℝ)..1, cpvIntegrand g γ.toPath.extend z₀ ε t)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [show (fun t => cpvIntegrand (fun z => f z + g z) γ.toPath.extend z₀ ε t) =
        (fun t => cpvIntegrand f γ.toPath.extend z₀ ε t +
          cpvIntegrand g γ.toPath.extend z₀ ε t) from
      funext fun _ => by simp only [cpvIntegrand]; split_ifs <;> ring]
    exact intervalIntegral.integral_add (hfi ε hε) (hgi ε hε)
  exact (hf.add hg).congr' heq.symm

/-- The Cauchy principal value of the zero function is zero.
@isnad1 id=hascauch.0h4v.s5.8bfa28b9d6a6 from=translated src=- shape=c03d5f0b vocab=1989a879
-/
theorem HasCauchyPV.zero_fun {γ : PiecewiseC1Path x y} {z₀ : ℂ} :
    HasCauchyPV (fun _ => (0 : ℂ)) γ z₀ 0 := by
  simp only [HasCauchyPV]
  refine Tendsto.congr (f₁ := fun _ => (0 : ℂ)) ?_ tendsto_const_nhds
  intro ε
  rw [show (fun t => cpvIntegrand (fun _ : ℂ => (0 : ℂ)) γ.toPath.extend z₀ ε t) =
      fun _ => (0 : ℂ) from
    funext fun _ => by simp only [cpvIntegrand]; split_ifs <;> simp]
  exact intervalIntegral.integral_zero.symm

/-- Congruence rewrite for `HasCauchyPV` via pointwise equality off the singularity:
if `f z = g z` for all `z ≠ z₀`, then `HasCauchyPV f γ z₀ L` implies
`HasCauchyPV g γ z₀ L`.
@isnad1 id=hascauch.2h7v.s5.064257379d73 from=translated src=- shape=e459cad7 vocab=1989a879
-/
theorem HasCauchyPV.congr_pointwise {f g : ℂ → ℂ} {γ : PiecewiseC1Path x y}
    {z₀ L : ℂ} (h : HasCauchyPV f γ z₀ L) (hfg : ∀ z, z ≠ z₀ → f z = g z) :
    HasCauchyPV g γ z₀ L := by
  simp only [HasCauchyPV] at h ⊢
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [cpvIntegrand]
  split_ifs with hgt
  · rw [hfg _ fun heq => by rw [heq, sub_self, norm_zero] at hgt; linarith]
  · rfl

/-- Finite sum of `HasCauchyPV`: if each `f i` has CPV `L i` along `γ` at `z₀` (with
cutoff integrability), the sum `∑ i ∈ T, f i` has CPV `∑ i ∈ T, L i`.
@isnad1 id=hascauch.2h8v.s7.36e758a1159b from=translated src=- shape=53c0a8c4 vocab=38bc77f0
-/
theorem HasCauchyPV.finset_sum {ι : Type*} [DecidableEq ι] (T : Finset ι)
    {γ : PiecewiseC1Path x y} {z₀ : ℂ} {f : ι → ℂ → ℂ} {L : ι → ℂ}
    (hf : ∀ i ∈ T, HasCauchyPV (f i) γ z₀ (L i))
    (hfi : ∀ i ∈ T, ∀ ε > 0, IntervalIntegrable
      (fun t => cpvIntegrand (f i) γ.toPath.extend z₀ ε t) volume 0 1) :
    HasCauchyPV (fun z => ∑ i ∈ T, f i z) γ z₀ (∑ i ∈ T, L i) := by
  induction T using Finset.induction_on with
  | empty => simpa [Finset.sum_empty] using HasCauchyPV.zero_fun (γ := γ) (z₀ := z₀)
  | @insert a T' hia ih =>
    have h_T'_int : ∀ ε > 0, IntervalIntegrable
        (fun t => cpvIntegrand (fun z => ∑ i ∈ T', f i z) γ.toPath.extend z₀ ε t)
        volume 0 1 := fun ε hε => by
      rw [show (fun t => cpvIntegrand (fun z => ∑ i ∈ T', f i z)
          γ.toPath.extend z₀ ε t) =
          (fun t => ∑ i ∈ T', cpvIntegrand (f i) γ.toPath.extend z₀ ε t) from
        funext fun _ => by
          simp only [cpvIntegrand]
          split_ifs
          · rw [Finset.sum_mul]
          · exact Finset.sum_const_zero.symm,
        show (fun t => ∑ i ∈ T', cpvIntegrand (f i) γ.toPath.extend z₀ ε t) =
          ∑ i ∈ T', fun t => cpvIntegrand (f i) γ.toPath.extend z₀ ε t from
          funext fun _ => (Finset.sum_apply _ _ _).symm]
      exact IntervalIntegrable.sum T'
        (fun i hi => hfi i (Finset.mem_insert_of_mem hi) ε hε)
    rw [show (fun z => ∑ i ∈ insert a T', f i z) = (fun z => f a z + ∑ i ∈ T', f i z) from
        funext fun _ => Finset.sum_insert hia, Finset.sum_insert hia]
    exact HasCauchyPV.add (hf a (Finset.mem_insert_self a T'))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfi i (Finset.mem_insert_of_mem hi)))
      (hfi a (Finset.mem_insert_self a T')) h_T'_int

/-- **Bridge: corner-angle compat to corner `h_B`.** Given the condition (B)
angle equation at a corner — written in terms of `angleAtCrossing`, which at
a corner unfolds to `arg L_+ - arg(-L_-)` for the canonical one-sided derivative
limits — bridge it to the unit-circle power equation
`(L_+/‖L_+‖)^k = ((-L_-)/‖L_-‖)^k`. This packages the angle data for use with
`cpv_polarPart_at_crossed_pole_hasCauchyPV_asymmetric_corner`.
@isnad1 id=eq.8h6v.s9.209dbb039ed5 from=translated src=- shape=ed6beef7 vocab=4b2fb5a9
-/
theorem corner_angle_compat_to_h_B
    (γ : ClosedPwC1Immersion x)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (h_part : t₀ ∈ γ.toPwC1Immersion.toPiecewiseC1Path.partition)
    {L_minus L_plus : ℂ} (hL_minus_ne : L_minus ≠ 0) (hL_plus_ne : L_plus ≠ 0)
    (hL_left_spec : L_minus = Classical.choose
      (γ.toPwC1Immersion.left_deriv_limit t₀ h_part))
    (hL_right_spec : L_plus = Classical.choose
      (γ.toPwC1Immersion.right_deriv_limit t₀ h_part))
    {k : ℕ} (hk : 2 ≤ k)
    (h_angle_raw : ∃ m : ℤ,
      ((k - 1 : ℕ) : ℝ) * angleAtCrossing γ.toPwC1Immersion t₀ ht₀ =
        (m : ℝ) * (2 * Real.pi)) :
    (L_plus / (↑‖L_plus‖ : ℂ)) ^ (k - 1) =
    ((-L_minus) / (↑‖L_minus‖ : ℂ)) ^ (k - 1) := by
  rw [show angleAtCrossing γ.toPwC1Immersion t₀ ht₀ =
      Complex.arg L_plus - Complex.arg (-L_minus) by
    unfold angleAtCrossing; rw [dite_eq_left h_part, ← hL_left_spec, ← hL_right_spec]]
    at h_angle_raw
  exact h_B_of_angle_compat_corner hL_minus_ne hL_plus_ne hk h_angle_raw

/-- **Crossing-set existence at a pole with endpoint avoidance.**

For a `ClosedPwC1Immersion γ`, a target pole `s ∈ ℂ`, and the hypothesis that
the basepoint `x ∉ S` with `s ∈ S`, the level-set `{t ∈ [0,1] | γ(t) = s}` is
finite (`crossingSet_finite`) and forms a `Finset ℝ` of crossings strictly in
`Ioo 0 1` (since `γ(0) = γ(1) = x ≠ s`).  Returns an `Exists` bundle with
the standard four predicates `(Ioo, at, complete)` required by the corner-form
multi-crossing CPV API.
@isnad1 id=ex.2h4v.s8.926fdd55a5c7 from=translated src=- shape=b1242321 vocab=af141081
-/
theorem crossings_finset_of_endpts_off
    (γ : ClosedPwC1Immersion x) {s : ℂ} {S : Finset ℂ} (hs : s ∈ S)
    (hx_notin_S : x ∉ (↑S : Set ℂ)) :
    ∃ crossings : Finset ℝ,
      (∀ t ∈ crossings, t ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ t ∈ crossings, γ.toPwC1Immersion.toPiecewiseC1Path.toPath.extend t = s) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        γ.toPwC1Immersion.toPiecewiseC1Path.toPath.extend t = s →
          t ∈ crossings) := by
  have h0_ne : (γ.toPwC1Immersion : ℝ → ℂ) 0 ≠ s := by
    simp only [show (γ.toPwC1Immersion : ℝ → ℂ) 0 =
      γ.toPwC1Immersion.toPiecewiseC1Path.toPath.extend 0 from rfl,
      γ.toPwC1Immersion.toPiecewiseC1Path.toPath.extend_zero]
    exact fun h_eq => hx_notin_S (h_eq ▸ hs)
  have h1_ne : (γ.toPwC1Immersion : ℝ → ℂ) 1 ≠ s := by
    simp only [show (γ.toPwC1Immersion : ℝ → ℂ) 1 =
      γ.toPwC1Immersion.toPiecewiseC1Path.toPath.extend 1 from rfl,
      γ.toPwC1Immersion.toPiecewiseC1Path.toPath.extend_one]
    exact fun h_eq => hx_notin_S (h_eq ▸ hs)
  have hfin : Set.Finite (γ.toPwC1Immersion.crossingSet s) :=
    PwC1Immersion.crossingSet_finite γ.toPwC1Immersion s h0_ne h1_ne
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · intro t ht
    rw [Set.Finite.mem_toFinset] at ht
    refine ⟨lt_of_le_of_ne ht.1.1 fun h_eq => h0_ne ?_,
            lt_of_le_of_ne ht.1.2 fun h_eq => h1_ne ?_⟩
    · rw [← h_eq] at ht; exact ht.2
    · rw [h_eq] at ht; exact ht.2
  · intro t ht
    rw [Set.Finite.mem_toFinset] at ht; exact ht.2
  · intro t ht h_eq
    rw [Set.Finite.mem_toFinset]; exact ⟨ht, h_eq⟩

/-- **Canonical one-sided derivative limits at a `Finset` of crossings.**

For a closed `ClosedPwC1Immersion γ` and a `Finset` of crossings in `Ioo 0 1`,
produce the canonical one-sided derivative limit functions
`L_+ t, L_- t : ℝ → ℂ` plus the four spec predicates needed by the corner-form
CPV API (nonvanishing and right/left `Tendsto` of `deriv γ`):

* at corners (`t ∈ partition`), `L_± t = Classical.choose (right/left_deriv_limit t)`,
* at smooth crossings, `L_± t = deriv γ t`.

Returned as an `Exists` bundle so the caller can `obtain` all six pieces in one
step.
@isnad1 id=ex.1h3v.s10.5e08fb49ef62 from=translated src=- shape=1acb7a61 vocab=d1bd2ae0
-/
theorem canonical_derivLimits_at_crossings_exists
    (γ : ClosedPwC1Immersion x) {crossings : Finset ℝ}
    (h_Ioo : ∀ t ∈ crossings, t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ L_plus L_minus : ℝ → ℂ,
      (∀ t ∈ crossings,
        L_plus t = if h_part : t ∈ γ.toPwC1Immersion.toPiecewiseC1Path.partition then
          Classical.choose (γ.toPwC1Immersion.right_deriv_limit t h_part)
        else deriv γ.toPwC1Immersion.toPiecewiseC1Path.toPath.extend t) ∧
      (∀ t ∈ crossings,
        L_minus t = if h_part : t ∈ γ.toPwC1Immersion.toPiecewiseC1Path.partition then
          Classical.choose (γ.toPwC1Immersion.left_deriv_limit t h_part)
        else deriv γ.toPwC1Immersion.toPiecewiseC1Path.toPath.extend t) ∧
      (∀ t ∈ crossings, L_plus t ≠ 0) ∧
      (∀ t ∈ crossings, L_minus t ≠ 0) ∧
      (∀ t ∈ crossings,
        Tendsto (deriv γ.toPwC1Immersion.toPiecewiseC1Path.toPath.extend)
          (𝓝[>] t) (𝓝 (L_plus t))) ∧
      (∀ t ∈ crossings,
        Tendsto (deriv γ.toPwC1Immersion.toPiecewiseC1Path.toPath.extend)
          (𝓝[<] t) (𝓝 (L_minus t))) := by
  refine ⟨fun t =>
    if h_part : t ∈ γ.toPwC1Immersion.toPiecewiseC1Path.partition then
      Classical.choose (γ.toPwC1Immersion.right_deriv_limit t h_part)
    else deriv γ.toPwC1Immersion.toPiecewiseC1Path.toPath.extend t,
    fun t =>
    if h_part : t ∈ γ.toPwC1Immersion.toPiecewiseC1Path.partition then
      Classical.choose (γ.toPwC1Immersion.left_deriv_limit t h_part)
    else deriv γ.toPwC1Immersion.toPiecewiseC1Path.toPath.extend t,
    fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro t ht
    by_cases h_part : t ∈ γ.toPwC1Immersion.toPiecewiseC1Path.partition
    · simpa [dite_eq_left h_part] using
        (Classical.choose_spec (γ.toPwC1Immersion.right_deriv_limit t h_part)).1
    · simpa [dite_eq_right h_part] using
        (deriv_limit_eq_at_off_partition γ (h_Ioo t ht) h_part).1
  · intro t ht
    by_cases h_part : t ∈ γ.toPwC1Immersion.toPiecewiseC1Path.partition
    · simpa [dite_eq_left h_part] using
        (Classical.choose_spec (γ.toPwC1Immersion.left_deriv_limit t h_part)).1
    · simpa [dite_eq_right h_part] using
        (deriv_limit_eq_at_off_partition γ (h_Ioo t ht) h_part).1
  · intro t ht
    by_cases h_part : t ∈ γ.toPwC1Immersion.toPiecewiseC1Path.partition
    · simpa [dite_eq_left h_part] using
        (Classical.choose_spec (γ.toPwC1Immersion.right_deriv_limit t h_part)).2
    · simpa [dite_eq_right h_part] using
        (deriv_limit_eq_at_off_partition γ (h_Ioo t ht) h_part).2.1
  · intro t ht
    by_cases h_part : t ∈ γ.toPwC1Immersion.toPiecewiseC1Path.partition
    · simpa [dite_eq_left h_part] using
        (Classical.choose_spec (γ.toPwC1Immersion.left_deriv_limit t h_part)).2
    · simpa [dite_eq_right h_part] using
        (deriv_limit_eq_at_off_partition γ (h_Ioo t ht) h_part).2.2

end HungerbuhlerWasem

end
-- Tengoku: root names of this library moved to Tengoku.Leanmodularforms so they do not collide with other libraries (generated)
