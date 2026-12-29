/-
Copyright (c) 2026 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/

module

public import Tengoku

/-!
# Auxiliary lemmas for `SchwartzMap`

This file collects small lemmas and constructors for `SchwartzMap` that are missing from
Mathlib, in particular a constructor `SchwartzMap.mkOfCocompact` which builds a Schwartz map
from a decay condition that only needs to hold eventually at infinity (cocompactly), rather
than for all `x`.
-/
namespace Tengoku.SpherePackingOrig end Tengoku.SpherePackingOrig open Tengoku.SpherePackingOrig
open ContDiff SchwartzMap

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/--
@isnad1 id=eq.2h4v.s7.062d542761da from=translated src=- shape=63bce26c vocab=fae623ae
-/
@[simp]
public lemma SchwartzMap.mk_apply {f : E → F} {smooth : ContDiff ℝ ∞ f}
    {decay : ∀ (k n : ℕ), ∃ C : ℝ, ∀ x : E, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ C} (x : E) :
  (⟨f, smooth, decay⟩ : 𝓢(E, F)) x = f x := rfl

/--
@isnad1 id=le.0h1v.s4.761521618c79 from=translated src=- shape=cc86371d vocab=fdc0aac7
-/
@[local simp]
public lemma _root_.Tengoku.SpherePackingOrig.natCast_le_coe_top {n : ℕ} : (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞) :=
  WithTop.coe_le_coe.2 (by simp)

open Filter Topology

/-- Construct a `SchwartzMap` from a smooth function `f` whose Schwartz decay bounds only need
to hold eventually at infinity (i.e. cocompactly), rather than for every `x`. This relaxes the
hypothesis of the anonymous-constructor form `⟨f, smooth, decay⟩`, since on a bounded region a
continuous function is automatically bounded.-/
@[expose, simps]
public def SchwartzMap.mkOfCocompact (f : E → F) (smooth : ContDiff ℝ ∞ f)
    (decay : ∀ k n : ℕ, ∃ C : ℝ, ∀ᶠ x in cocompact E, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ C) :
    𝓢(E, F) where
  toFun := f
  smooth' := smooth
  decay' k n := by
    obtain ⟨C, hC⟩ := decay k n
    rw [Filter.Eventually, Filter.mem_cocompact] at hC
    obtain ⟨t, ht, ht'⟩ := hC
    simp only [Set.subset_def, Set.mem_compl_iff, Set.mem_ofPred_eq] at ht'
    set g : E → ℝ := fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖
    have : Continuous g := by
      apply Continuous.mul
      · fun_prop
      have := smooth.continuous_iteratedFDeriv (m := n) (by simp)
      fun_prop
    obtain ⟨C', hC'⟩ := ht.exists_bound_of_continuousOn this.continuousOn
    simp only [norm_mul, norm_pow, norm_norm, g] at hC'
    use max C C'
    grind
-- Tengoku: 1 registration(s) of this module made local so they do not change other libraries (generated)
-- Tengoku: root names of this library moved to Tengoku.SpherePackingOrig so they do not collide with other libraries (generated)
