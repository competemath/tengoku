import Tengoku.Seed.Analysis.Calculus.IteratedDeriv.Defs
import Tengoku.Seed.Analysis.Calculus.ContDiff.Comp

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Smooth gluing from matching one-sided derivative jets

If a real-parameter curve is smooth on each closed half-line and all of its
one-sided derivatives agree at the common endpoint, its piecewise glue is
smooth. The derivatives are actual `iteratedDerivWithin` values. No smooth
extension across the endpoint is assumed for either branch.

This is the gluing step needed after the left endpoint regularity and the
right Taylor--Borel construction in Lemmas 11.5--11.6. It does not construct a
right branch with arbitrary prescribed jets.
-/

noncomputable section

open Set
open scoped ContDiff

namespace NavierStokes.EndpointExtension

/-- Take the left branch through the joining point, and the right branch after it.-/
def glue {V : Type*} (a : ℝ) (left right : ℝ → V) (x : ℝ) : V :=
  if x ≤ a then left x else right x

/--
@isnad1 id=eq.1h5v.s4.10f5a62d9924 from=translated src=- shape=78dc35db vocab=9c98f190
-/
theorem glue_eq_left {V : Type*} {a x : ℝ} {left right : ℝ → V} (hx : x ≤ a) :
    glue a left right x = left x := by
  simp only [glue, ite_eq_left hx]

/--
@isnad1 id=eq.1h5v.s4.bf27f4d2005c from=translated src=- shape=fedb21ba vocab=ffc7dce0
-/
theorem glue_eq_right {V : Type*} {a x : ℝ} {left right : ℝ → V} (hx : a < x) :
    glue a left right x = right x := by
  simp only [glue, ite_eq_right (not_le_of_gt hx)]

/-- Matching endpoint values let the glued function agree with the right
branch on its entire closed half-line, including the joining point.
@isnad1 id=eqon.1h4v.s5.0cb6fc5937c9 from=translated src=- shape=2aae8404 vocab=41e8346f
-/
theorem glue_eqOn_right {V : Type*} {a : ℝ} {left right : ℝ → V}
    (hvalue : left a = right a) : EqOn (glue a left right) right (Ici a) := by
  intro x hx
  by_cases hxa : x ≤ a
  · have hEq : x = a := le_antisymm hxa hx
    subst x
    simpa only [glue, ite_eq_left le_rfl] using hvalue
  · simp only [glue, ite_eq_right hxa]

/-- Gluing preserves a right-hand time-support bound.
@isnad1 id=eq.4h6v.s6.a824131463a5 from=translated src=- shape=d3e13e32 vocab=1c475a24
-/
theorem glue_vanishes_from {V : Type*} [Zero V] {a b : ℝ} {left right : ℝ → V}
    (hab : a ≤ b) (hvalue : left a = right a)
    (hzero : ∀ x, b ≤ x → right x = 0) :
    ∀ x, b ≤ x → glue a left right x = 0 := by
  intro x hx
  rw [glue_eqOn_right hvalue (hab.trans hx)]
  exact hzero x hx

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- First-order gluing: compatible one-sided derivatives combine into an
ordinary derivative at the join, as well as away from it.
@isnad1 id=hasderiv.4h7v.s7.4fa207dd95bc from=translated src=- shape=8c9c3dbb vocab=e3f04d0a
-/
theorem hasDerivAt_glue {a : ℝ} {left right leftDeriv rightDeriv : ℝ → V}
    (hleft : ∀ x ≤ a, HasDerivWithinAt left (leftDeriv x) (Iic a) x)
    (hright : ∀ x, a ≤ x → HasDerivWithinAt right (rightDeriv x) (Ici a) x)
    (hvalue : left a = right a) (hderiv : leftDeriv a = rightDeriv a) (x : ℝ) :
    HasDerivAt (glue a left right) (glue a leftDeriv rightDeriv x) x := by
  have hL (y : ℝ) (hy : y ≤ a) :
      HasDerivWithinAt (glue a left right) (leftDeriv y) (Iic a) y :=
    (hleft y hy).congr_of_mem (fun z hz => glue_eq_left hz) hy
  have hR (y : ℝ) (hy : a ≤ y) :
      HasDerivWithinAt (glue a left right) (rightDeriv y) (Ici a) y :=
    (hright y hy).congr_of_mem (glue_eqOn_right hvalue) hy
  rcases lt_trichotomy x a with hlt | heq | hgt
  · simpa only [glue, ite_eq_left hlt.le] using (hL x hlt.le).hasDerivAt (Iic_mem_nhds hlt)
  · subst x
    have hright' : HasDerivWithinAt (glue a left right) (leftDeriv a) (Ici a) a := by
      rw [hderiv]
      exact hR a le_rfl
    have h := (hL a le_rfl).union hright'
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ, glue, ite_eq_left le_rfl] using h
  · simpa only [glue, ite_eq_right (not_le_of_gt hgt)] using
      (hR x hgt.le).hasDerivAt (Ici_mem_nhds hgt)

/-- Glue the genuine `n`-th derivatives on the two closed half-lines.-/
def gluedJet (a : ℝ) (left right : ℝ → V) (n : ℕ) : ℝ → V :=
  glue a (iteratedDerivWithin n left (Iic a)) (iteratedDerivWithin n right (Ici a))

/-- Smoothness on each side supplies the next derivative; matching endpoint
jets makes every glued jet ordinarily differentiable across the endpoint.
@isnad1 id=hasderiv.3h6v.s7.f3c4f6c300a2 from=translated src=- shape=c6780e2b vocab=62502f8b
-/
theorem hasDerivAt_gluedJet {a : ℝ} {left right : ℝ → V}
    (hleft : ContDiffOn ℝ ∞ left (Iic a))
    (hright : ContDiffOn ℝ ∞ right (Ici a))
    (hmatch : ∀ n : ℕ,
      iteratedDerivWithin n left (Iic a) a = iteratedDerivWithin n right (Ici a) a)
    (n : ℕ) (x : ℝ) :
    HasDerivAt (gluedJet a left right n) (gluedJet a left right (n + 1) x) x := by
  apply hasDerivAt_glue
  · intro y hy
    have hd := (hleft.differentiableOn_iteratedDerivWithin (m := n)
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n)
      (uniqueDiffOn_Iic a) y hy).hasDerivWithinAt
    simpa only [iteratedDerivWithin_succ] using hd
  · intro y hy
    have hd := (hright.differentiableOn_iteratedDerivWithin (m := n)
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n)
      (uniqueDiffOn_Ici a) y hy).hasDerivWithinAt
    simpa only [iteratedDerivWithin_succ] using hd
  · exact hmatch n
  · exact hmatch (n + 1)

/-- Every ordinary derivative of the glued function is exactly the appropriate
piecewise one-sided derivative, including at the joining point.
@isnad1 id=eq.3h5v.s7.a7fe02d6d99a from=translated src=- shape=fe650ef7 vocab=220d19fb
-/
theorem iteratedDeriv_glue {a : ℝ} {left right : ℝ → V}
    (hleft : ContDiffOn ℝ ∞ left (Iic a))
    (hright : ContDiffOn ℝ ∞ right (Ici a))
    (hmatch : ∀ n : ℕ,
      iteratedDerivWithin n left (Iic a) a = iteratedDerivWithin n right (Ici a) a)
    (n : ℕ) :
    iteratedDeriv n (glue a left right) = gluedJet a left right n := by
  induction n with
  | zero => simp only [iteratedDeriv_zero, gluedJet, iteratedDerivWithin_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (hasDerivAt_gluedJet hleft hright hmatch n x).deriv

/-- Main smooth gluing theorem. The inputs require smoothness only on each
closed half-line and matching actual one-sided jets.
@isnad1 id=contdiff.3h4v.s7.b3fa4bda4daf from=translated src=- shape=2015ae68 vocab=56a91817
-/
theorem contDiff_glue {a : ℝ} {left right : ℝ → V}
    (hleft : ContDiffOn ℝ ∞ left (Iic a))
    (hright : ContDiffOn ℝ ∞ right (Ici a))
    (hmatch : ∀ n : ℕ,
      iteratedDerivWithin n left (Iic a) a = iteratedDerivWithin n right (Ici a) a) :
    ContDiff ℝ ∞ (glue a left right) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [iteratedDeriv_glue hleft hright hmatch n]
  intro x
  exact (hasDerivAt_gluedJet hleft hright hmatch n x).differentiableAt

/-- The smooth glue preserves every prescribed endpoint jet.
@isnad1 id=eq.3h5v.s7.5abd057834df from=translated src=- shape=8b5d0395 vocab=244eb450
-/
theorem iteratedDeriv_glue_at_join {a : ℝ} {left right : ℝ → V}
    (hleft : ContDiffOn ℝ ∞ left (Iic a))
    (hright : ContDiffOn ℝ ∞ right (Ici a))
    (hmatch : ∀ n : ℕ,
      iteratedDerivWithin n left (Iic a) a = iteratedDerivWithin n right (Ici a) a)
    (n : ℕ) :
    iteratedDeriv n (glue a left right) a = iteratedDerivWithin n left (Iic a) a := by
  rw [iteratedDeriv_glue hleft hright hmatch n]
  exact glue_eq_left le_rfl

/-- Every within-derivative of the zero curve is zero.
@isnad1 id=eq.0h3v.s6.869238f3da4d from=translated src=- shape=97164b2e vocab=2d0c3e9f
-/
theorem iteratedDerivWithin_zero_curve (s : Set ℝ) (n : ℕ) :
    iteratedDerivWithin n (fun _ : ℝ => (0 : V)) s = fun _ => 0 := by
  induction n with
  | zero => simp only [iteratedDerivWithin_zero]
  | succ n ih =>
    funext x
    simp only [iteratedDerivWithin_succ, ih, derivWithin_fun_const, Pi.zero_apply]

/-- An actually constructed extension in the flat case: if all left jets
vanish, extension by zero to the right is smooth.
@isnad1 id=contdiff.2h3v.s7.95a5a256c315 from=translated src=- shape=53390b35 vocab=ea24b0fa
-/
theorem contDiff_zero_extension {a : ℝ} {left : ℝ → V}
    (hleft : ContDiffOn ℝ ∞ left (Iic a))
    (hflat : ∀ n : ℕ, iteratedDerivWithin n left (Iic a) a = 0) :
    ContDiff ℝ ∞ (glue a left (fun _ => 0)) := by
  apply contDiff_glue hleft contDiffOn_const
  intro n
  rw [hflat n, iteratedDerivWithin_zero_curve]

end Normed

end NavierStokes.EndpointExtension
