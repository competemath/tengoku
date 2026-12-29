module

public import Tengoku

/-!
# Behaviour as the Imaginary Part Tends to Infinity

Auxiliary lemmas about the `atImInfty` filter on the upper half-plane.
-/

@[expose] public section
namespace Tengoku.SpherePackingOrig end Tengoku.SpherePackingOrig open Tengoku.SpherePackingOrig 
/-
Probably put this at Analysis/Complex/UpperHalfPlane/FunctionsBoundedAtInfty.lean
-/

open UpperHalfPlane Filter Topology

/--
@isnad1 id=iff.0h1v.s4.d27800f01d08 from=translated src=- shape=51b82dae vocab=e7e6bf37
-/
lemma Filter.eventually_atImInfty {p : ℍ → Prop} :
    (∀ᶠ x in atImInfty, p x) ↔ ∃ A : ℝ, ∀ z : ℍ, A ≤ z.im → p z :=
  atImInfty_mem (Set.ofPred p)

/--
@isnad1 id=tendsto.0h0v.s3.1ce7ad19a7be from=translated src=- shape=ee480663 vocab=1a49ad58
-/
lemma Filter.tendsto_im_atImInfty : Tendsto (fun x : ℍ ↦ x.im) atImInfty atTop :=
  tendsto_iff_comap.mpr fun ⦃_⦄ a => a

/-- If f tends to c ≠ 0 at infinity, then f ≠ 0 as a function.

This packages the common argument: if f = 0, then f → 0, but also f → c by hypothesis.
By uniqueness of limits, 0 = c, contradicting c ≠ 0.
@isnad1 id=ne.2h2v.s5.6d58d482faeb from=translated src=- shape=6e87497d vocab=38341d69
-/
lemma _root_.Tengoku.SpherePackingOrig.ne_zero_of_tendsto_ne_zero {f : ℍ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hf : Tendsto f atImInfty (nhds c)) : f ≠ 0 := fun h =>
  hc (tendsto_nhds_unique tendsto_const_nhds (h ▸ hf)).symm
-- Tengoku: root names of this library moved to Tengoku.SpherePackingOrig so they do not collide with other libraries (generated)
