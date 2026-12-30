import Tengoku.NavierStokesEuler.NavierStokes.ProblemStatement
import Tengoku.Seed.Analysis.Calculus.FDeriv.Symmetric
import Tengoku.Seed.Analysis.Calculus.FDeriv.Add
import Tengoku.Seed.Tactic.Abel
import Tengoku.Seed.Tactic.FinCases

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# The physical Euclidean curl

All derivatives in this file are genuine Fréchet derivatives on the Euclidean
space used in `ProblemStatement`. In particular, mixed-partial symmetry is
proved from C² regularity, rather than assumed for formal derivative symbols.
-/

noncomputable section

namespace NavierStokes.SpatialCurl

open ProblemStatement Set Filter
open scoped BigOperators ContDiff Topology

/-- The `(j,i)` entry of a spatial derivative.-/
def derivativeEntry (i j : Fin 3) : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp (ContinuousLinearMap.apply ℝ Space (coordinateVector i))

/--
@isnad1 id=eq.0h3v.s12.9be8abbc063c from=translated src=- shape=1c868880 vocab=938c0bf4
-/
@[simp] theorem derivativeEntry_apply (i j : Fin 3) (L : Space →L[ℝ] Space) :
    derivativeEntry i j L = (L (coordinateVector i)) j := rfl

/-- The usual antisymmetric part of a Jacobian, identified with a vector.-/
def curlLinear : (Space →L[ℝ] Space) →L[ℝ] Space :=
  (derivativeEntry 1 2 - derivativeEntry 2 1).smulRight (coordinateVector 0) +
  (derivativeEntry 2 0 - derivativeEntry 0 2).smulRight (coordinateVector 1) +
  (derivativeEntry 0 1 - derivativeEntry 1 0).smulRight (coordinateVector 2)

/--
@isnad1 id=eq.0h1v.s12.0cb356bfab91 from=translated src=- shape=f7bedc53 vocab=2c222cfe
-/
@[simp] theorem curlLinear_apply_zero (L : Space →L[ℝ] Space) :
    (curlLinear L) 0 = (L (coordinateVector 1)) 2 - (L (coordinateVector 2)) 1 := by
  simp [curlLinear, coordinateVector]

/--
@isnad1 id=eq.0h1v.s12.b67d5876b504 from=translated src=- shape=f7bedc53 vocab=2c222cfe
-/
@[simp] theorem curlLinear_apply_one (L : Space →L[ℝ] Space) :
    (curlLinear L) 1 = (L (coordinateVector 2)) 0 - (L (coordinateVector 0)) 2 := by
  simp [curlLinear, coordinateVector]

/--
@isnad1 id=eq.0h1v.s12.2972779bc353 from=translated src=- shape=f7bedc53 vocab=2c222cfe
-/
@[simp] theorem curlLinear_apply_two (L : Space →L[ℝ] Space) :
    (curlLinear L) 2 = (L (coordinateVector 0)) 1 - (L (coordinateVector 1)) 0 := by
  simp [curlLinear, coordinateVector]

/-- Curl of a potential on physical Euclidean three-space.-/
def curl (A : Space → Space) (x : Space) : Space := curlLinear (fderiv ℝ A x)

/-- Curl taken only in space, with the physical time held fixed.-/
def spatialCurl (A : VelocityField) : VelocityField :=
  fun z => curl (fun y => A (z.1, y)) z.2

/-- Actual mixed-partial symmetry, obtained from Schwarz's theorem.
@isnad1 id=eq.1h4v.s14.b73b164c9cf3 from=translated src=- shape=412dc32d vocab=a20bad52
-/
theorem mixed_partial_symmetry {A : Space → Space} {x : Space}
    (hA : ContDiffAt ℝ 2 A x) (i j : Fin 3) :
    fderiv ℝ (fderiv ℝ A) x (coordinateVector i) (coordinateVector j) =
      fderiv ℝ (fderiv ℝ A) x (coordinateVector j) (coordinateVector i) := by
  exact (hA.isSymmSndFDerivAt (by simp)).eq (coordinateVector i) (coordinateVector j)

/-- Differentiating the curl is applying a fixed continuous linear map to
the actual second derivative of its potential.
@isnad1 id=eq.1h2v.s12.69a5260e6981 from=translated src=- shape=4a6f9a14 vocab=969fde19
-/
theorem fderiv_curl {A : Space → Space} {x : Space}
    (hA : ContDiffAt ℝ 2 A x) :
    fderiv ℝ (curl A) x = curlLinear.comp (fderiv ℝ (fderiv ℝ A) x) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ A) x :=
    (hA.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (curlLinear.hasFDerivAt.comp x hd.hasFDerivAt).fderiv

/-- Divergence of curl is zero for every C² potential at the point in question.
@isnad1 id=eq.1h2v.s10.94056c56c4a3 from=translated src=- shape=48c9a706 vocab=aa81d311
-/
theorem divergence_curl {A : Space → Space} {x : Space}
    (hA : ContDiffAt ℝ 2 A x) :
    (∑ i : Fin 3, (fderiv ℝ (curl A) x (coordinateVector i)) i) = 0 := by
  rw [fderiv_curl hA]
  rw [Fin.sum_univ_three]
  simp only [ContinuousLinearMap.comp_apply, curlLinear_apply_zero,
    curlLinear_apply_one, curlLinear_apply_two]
  have h01 := congrArg (fun v : Space => v 2) (mixed_partial_symmetry hA 0 1)
  have h02 := congrArg (fun v : Space => v 1) (mixed_partial_symmetry hA 0 2)
  have h12 := congrArg (fun v : Space => v 0) (mixed_partial_symmetry hA 1 2)
  dsimp at h01 h02 h12
  rw [h01, h02, h12]
  abel

/-- The divergence in the actual PDE target vanishes on every C² spatial
slice, including the time-zero slice when its spatial regularity is given.
@isnad1 id=eq.1h3v.s8.7a8685d4188b from=translated src=- shape=176b0106 vocab=2b6d2d26
-/
theorem spatialDivergence_spatialCurl (A : VelocityField) (t : ℝ) (x : Space)
    (hA : ContDiffAt ℝ 2 (fun y : Space => A (t, y)) x) :
    spatialDivergence (spatialCurl A) t x = 0 := by
  change (∑ i : Fin 3,
    (fderiv ℝ (curl (fun y : Space => A (t, y))) x (coordinateVector i)) i) = 0
  exact divergence_curl hA

/-- One derivative of regularity is sufficient for taking the curl.
@isnad1 id=contdiff.2h4v.s9.4eb7341e3301 from=translated src=- shape=a409a53d vocab=9e40f068
-/
theorem contDiffAt_curl {A : Space → Space} {x : Space} {m n : WithTop ℕ∞}
    (hA : ContDiffAt ℝ n A x) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (curl A) x :=
  curlLinear.contDiff.comp_contDiffAt x (hA.fderiv_right hmn)

/--
@isnad1 id=contdiff.2h3v.s9.0cf97641cd4c from=translated src=- shape=d4fb8021 vocab=8f92ddeb
-/
theorem contDiff_curl {A : Space → Space} {m n : WithTop ℕ∞}
    (hA : ContDiff ℝ n A) (hmn : m + 1 ≤ n) : ContDiff ℝ m (curl A) :=
  curlLinear.contDiff.comp (hA.fderiv_right hmn)

/-- Joint spacetime smoothness is preserved, with loss of one derivative.
@isnad1 id=contdiff.2h3v.s9.8d5719876ec6 from=translated src=- shape=de8726d1 vocab=a62cfff9
-/
theorem contDiff_spatialCurl {A : VelocityField} {m n : WithTop ℕ∞}
    (hA : ContDiff ℝ n A) (hmn : m + 1 ≤ n) : ContDiff ℝ m (spatialCurl A) := by
  have hp : ContDiff ℝ n (fun p : SpaceTime × Space => A (p.1.1, p.2)) :=
    hA.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hd : ContDiff ℝ m
      (fun z : SpaceTime => fderiv ℝ (fun y : Space => A (z.1, y)) z.2) :=
    hp.fderiv contDiff_snd hmn
  exact curlLinear.contDiff.comp hd

/--
@isnad1 id=contdiff.2h4v.s9.70ebdb3f97c9 from=translated src=- shape=acac2f9e vocab=d47c3f98
-/
theorem contDiffAt_spatialCurl {A : VelocityField} {z : SpaceTime} {m n : WithTop ℕ∞}
    (hA : ContDiffAt ℝ n A z) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (spatialCurl A) z := by
  have hp : ContDiffAt ℝ n (fun p : SpaceTime × Space => A (p.1.1, p.2)) (z, z.2) :=
    hA.comp (z, z.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hd : ContDiffAt ℝ m
      (fun w : SpaceTime => fderiv ℝ (fun y : Space => A (w.1, y)) w.2) z :=
    hp.fderiv contDiffAt_snd hmn
  exact curlLinear.contDiff.comp_contDiffAt z hd

/-- Relative spacetime regularity suffices even at the endpoint of a time
interval, since the spatial derivative is taken on all of space.
@isnad1 id=contdiff.2h4v.s9.fb7ff9b80389 from=translated src=- shape=099f780b vocab=0a29de6d
-/
theorem contDiffOn_spatialCurl {A : VelocityField} {times : Set ℝ}
    {m n : WithTop ℕ∞} (hA : ContDiffOn ℝ n A (times ×ˢ (univ : Set Space)))
    (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (spatialCurl A) (times ×ˢ (univ : Set Space)) := by
  intro z hz
  have hp : ContDiffWithinAt ℝ n
      (fun p : SpaceTime × Space => A (p.1.1, p.2))
      ((times ×ˢ (univ : Set Space)) ×ˢ (univ : Set Space)) (z, z.2) := by
    apply (hA z hz).comp (z, z.2)
      (contDiff_fst.fst.prodMk contDiff_snd).contDiffWithinAt
    intro p hp
    exact ⟨hp.1.1, mem_univ _⟩
  have hd : ContDiffWithinAt ℝ m
      (fun w : SpaceTime => fderivWithin ℝ (fun y : Space => A (w.1, y)) univ w.2)
      (times ×ˢ (univ : Set Space)) z :=
    hp.fderivWithin contDiffWithinAt_snd uniqueDiffOn_univ hmn hz (by simp)
  have hd' : ContDiffWithinAt ℝ m
      (fun w : SpaceTime => fderiv ℝ (fun y : Space => A (w.1, y)) w.2)
      (times ×ˢ (univ : Set Space)) z := by
    simpa only [fderivWithin_univ] using hd
  exact hd'.continuousLinearMap_comp curlLinear

/--
@isnad1 id=contdiff.2h4v.s9.551a9a29aa39 from=translated src=- shape=89457b57 vocab=9590b25d
-/
theorem contDiff_spatialSlice {A : VelocityField} {times : Set ℝ} {n : WithTop ℕ∞}
    (hA : ContDiffOn ℝ n A (times ×ˢ (univ : Set Space)))
    {t : ℝ} (ht : t ∈ times) : ContDiff ℝ n (fun x : Space => A (t, x)) :=
  hA.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨ht, mem_univ x⟩)

/--
@isnad1 id=eq.2h4v.s8.dcad4ee1918c from=translated src=- shape=fe902c64 vocab=06a8fa26
-/
theorem spatialDivergence_spatialCurl_on {A : VelocityField} {times : Set ℝ}
    (hA : ContDiffOn ℝ 2 A (times ×ˢ (univ : Set Space)))
    {t : ℝ} (ht : t ∈ times) (x : Space) :
    spatialDivergence (spatialCurl A) t x = 0 :=
  spatialDivergence_spatialCurl A t x (contDiff_spatialSlice hA ht).contDiffAt

/-- Equality of potentials on a neighborhood gives equality of their curls.
@isnad1 id=eq.1h3v.s6.a9b13590e48c from=translated src=- shape=bead67ce vocab=240e47c8
-/
theorem curl_eq_of_eventuallyEq {A B : Space → Space} {x : Space}
    (h : A =ᶠ[𝓝 x] B) : curl A x = curl B x := by
  unfold curl
  rw [h.fderiv_eq]

/--
@isnad1 id=eventual.1h3v.s6.e972039ab09c from=translated src=- shape=0c744481 vocab=240e47c8
-/
theorem curl_eventuallyEq {A B : Space → Space} {x : Space}
    (h : A =ᶠ[𝓝 x] B) : curl A =ᶠ[𝓝 x] curl B :=
  h.fderiv.mono fun _ h' => congrArg curlLinear h'

/-- A periodic potential gives a periodic curl; the identity also holds for
the totalized derivative at points without differentiability.
@isnad1 id=eq.1h3v.s7.490a3b3a5c13 from=translated src=- shape=0ca019ec vocab=79cd7475
-/
theorem curl_periodic {A : Space → Space} {a : Space}
    (h : ∀ x, A (x + a) = A x) : ∀ x, curl A (x + a) = curl A x := by
  intro x
  unfold curl
  congr 1
  rw [← fderiv_comp_add_right a]
  exact congrArg (fun f : Space → Space => fderiv ℝ f x) (funext h)

/--
@isnad1 id=unitspat.1h2v.s3.8a9f55563496 from=translated src=- shape=6556e18e vocab=4bcd34d9
-/
theorem spatialCurl_periodic {A : VelocityField} {times : Set ℝ}
    (hA : UnitSpatialPeriodsOn times A) : UnitSpatialPeriodsOn times (spatialCurl A) := by
  intro t ht x i
  exact curl_periodic (fun y => hA t ht y i) x

/--
@isnad1 id=eq.0h1v.s7.e8bf1a24a0a3 from=translated src=- shape=20ee5c8f vocab=c49d764f
-/
@[simp] theorem curl_zero (x : Space) : curl (fun _ => (0 : Space)) x = 0 := by
  simp [curl]

/--
@isnad1 id=eq.1h3v.s7.37634363a6f1 from=translated src=- shape=7abfc316 vocab=285df159
-/
theorem spatialCurl_eq_zero_of_timeSlice {A : VelocityField} {t : ℝ}
    (hA : ∀ x : Space, A (t, x) = 0) (x : Space) : spatialCurl A (t, x) = 0 := by
  change curl (fun y : Space => A (t, y)) x = 0
  rw [funext hA]
  exact curl_zero x

/--
@isnad1 id=compactf.1h1v.s3.f25d1e9ea5c6 from=translated src=- shape=2c86d966 vocab=2eef27a0
-/
theorem compactFutureTimeSupport_spatialCurl {A : VelocityField}
    (hA : CompactFutureTimeSupport A) : CompactFutureTimeSupport (spatialCurl A) := by
  obtain ⟨T, hT, hzero⟩ := hA
  exact ⟨T, hT, fun t ht x => spatialCurl_eq_zero_of_timeSlice (hzero t ht) x⟩

/--
@isnad1 id=eq.1h2v.s7.6f9fcf6043e0 from=translated src=- shape=1b5e1525 vocab=3b868085
-/
theorem curl_eq_zero_of_not_mem_tsupport {A : Space → Space} {x : Space}
    (hx : x ∉ tsupport A) : curl A x = 0 := by
  simp [curl, fderiv_of_notMem_tsupport ℝ hx]

/-- Taking a curl cannot enlarge closed spatial support.
@isnad1 id=le.0h1v.s7.a3ae9bd4c9e1 from=translated src=- shape=4845273c vocab=275e2294
-/
theorem tsupport_curl_subset (A : Space → Space) : tsupport (curl A) ⊆ tsupport A := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra h
  exact hx (curl_eq_zero_of_not_mem_tsupport h)

/--
@isnad1 id=hascompa.1h1v.s7.5a38b2849541 from=translated src=- shape=7861e8ca vocab=214dd393
-/
theorem hasCompactSupport_curl {A : Space → Space} (hA : HasCompactSupport A) :
    HasCompactSupport (curl A) :=
  hA.fderiv ℝ |>.comp_left (g := curlLinear) (map_zero curlLinear)

/--
@isnad1 id=le.0h2v.s7.b772976af54b from=translated src=- shape=2b286d27 vocab=6398ff83
-/
theorem tsupport_curl_cutoff_subset (χ : Space → ℝ) (A : Space → Space) :
    tsupport (curl (fun y => χ y • A y)) ⊆ tsupport χ :=
  (tsupport_curl_subset _).trans (tsupport_smul_subset_left χ A)

/--
@isnad1 id=hascompa.1h2v.s7.6c407f6709c7 from=translated src=- shape=b1d7cc74 vocab=a704be4a
-/
theorem hasCompactSupport_curl_cutoff {χ : Space → ℝ} (hχ : HasCompactSupport χ)
    (A : Space → Space) : HasCompactSupport (curl (fun y => χ y • A y)) :=
  hasCompactSupport_curl hχ.smul_right

/-- Multiplying the potential by a spatial cutoff and then taking its curl
gives a genuinely divergence-free field.
@isnad1 id=eq.2h3v.s10.d0e170b4ac32 from=translated src=- shape=5714b2f8 vocab=b778ba39
-/
theorem divergence_curl_cutoff {χ : Space → ℝ} {A : Space → Space} {x : Space}
    (hχ : ContDiffAt ℝ 2 χ x) (hA : ContDiffAt ℝ 2 A x) :
    (∑ i : Fin 3, (fderiv ℝ (curl (fun y => χ y • A y)) x (coordinateVector i)) i) = 0 :=
  divergence_curl (hχ.smul hA)

/-- A cutoff equal to one near a point preserves the original curl there.
@isnad1 id=eq.1h3v.s7.6ed90892e1b0 from=translated src=- shape=b0e1e7ee vocab=8f393825
-/
theorem curl_cutoff_eq {χ : Space → ℝ} {A : Space → Space} {x : Space}
    (hχ : ∀ᶠ y in 𝓝 x, χ y = 1) : curl (fun y => χ y • A y) x = curl A x := by
  apply curl_eq_of_eventuallyEq
  filter_upwards [hχ] with y hy
  simp [hy]

end NavierStokes.SpatialCurl
