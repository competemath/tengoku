import Tengoku.Seed.Analysis.Calculus.FDeriv.Extend
import Tengoku.Seed.Analysis.Calculus.TangentCone.Prod
import Tengoku.Seed.Topology.UniformSpace.UniformApproximation
import Tengoku.NavierStokesEuler.NavierStokes.ProblemStatement

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Joint spacetime endpoint regularity from locally uniform derivative limits

The domain is the concrete four-dimensional spacetime `ℝ × ℝ³`. All derivative
data below are full Frechet derivative tensors, and convergence is locally
uniform in the spatial variable in the tensor norm. Closed-side smoothness is
proved from these data, rather than included as a hypothesis.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.SpacetimeEndpoint

abbrev Space := ProblemStatement.Space
abbrev SpaceTime := ProblemStatement.SpaceTime

def openPast (T : ℝ) : Set SpaceTime := Iio T ×ˢ univ
def closedPast (T : ℝ) : Set SpaceTime := Iic T ×ˢ univ

/--
@isnad1 id=isopen.0h1v.s5.6bc0783bff71 from=translated src=- shape=1a6c1393 vocab=a80b5826
-/
theorem openPast_isOpen (T : ℝ) : IsOpen (openPast T) :=
  isOpen_Iio.prod isOpen_univ

/--
@isnad1 id=convex.0h1v.s6.2962eea607dd from=translated src=- shape=9bb0b988 vocab=3a805f2a
-/
theorem openPast_convex (T : ℝ) : Convex ℝ (openPast T) :=
  (convex_Iio T).prod convex_univ

/--
@isnad1 id=eq.0h1v.s5.3c8a36c14915 from=translated src=- shape=d709d7a6 vocab=6455d0ee
-/
theorem closure_openPast (T : ℝ) : closure (openPast T) = closedPast T := by
  simp only [openPast, closedPast, closure_prod_eq, closure_Iio, closure_univ]

/--
@isnad1 id=uniquedi.0h1v.s7.6d78d0d4702e from=translated src=- shape=9bb0b988 vocab=1e362f5e
-/
theorem closedPast_uniqueDiff (T : ℝ) : UniqueDiffOn ℝ (closedPast T) :=
  (uniqueDiffOn_Iic T).prod uniqueDiffOn_univ

/-- Extend by the boundary trace. Only closed-past smoothness is claimed.-/
def extendTrace {V : Type*} (T : ℝ) (f : SpaceTime → V) (L : Space → V)
    (z : SpaceTime) : V := if z.1 < T then f z else L z.2

/--
@isnad1 id=eq.1h5v.s5.3d0bc2a22cb7 from=translated src=- shape=35506254 vocab=d1e22ba2
-/
theorem extendTrace_of_lt {V : Type*} {T : ℝ} {f : SpaceTime → V} {L : Space → V}
    {z : SpaceTime} (hz : z.1 < T) : extendTrace T f L z = f z := by
  simp only [extendTrace, ite_eq_left hz]

/--
@isnad1 id=eq.0h5v.s4.13628d5c0076 from=translated src=- shape=caa702c9 vocab=47fb0d3d
-/
@[simp] theorem extendTrace_at {V : Type*} (T : ℝ) (f : SpaceTime → V)
    (L : Space → V) (x : Space) : extendTrace T f L (T, x) = L x := by
  simp only [extendTrace, lt_self_iff_false, ite_false]

section Normed

variable {V : Type*} [NormedAddCommGroup V]

/--
@isnad1 id=hasfderi.2h6v.s9.4f0656355a1d from=translated src=- shape=3885ee84 vocab=a69b7399
-/
theorem hasFDerivAt_extendTrace [NormedSpace ℝ V] {T : ℝ} {f : SpaceTime → V} {L : Space → V}
    {z : SpaceTime} {f' : SpaceTime →L[ℝ] V} (hz : z.1 < T)
    (hf : HasFDerivAt f f' z) : HasFDerivAt (extendTrace T f L) f' z := by
  apply hf.congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto z).eventually (Iio_mem_nhds hz)] with y hy
  exact extendTrace_of_lt hy

/-- Local-uniform limits of continuous spatial slices are continuous traces.
@isnad1 id=continuo.2h4v.s7.b2d9009a2024 from=translated src=- shape=be666451 vocab=4ba3f0d1
-/
theorem trace_continuous {T : ℝ} {f : SpaceTime → V} {L : Space → V}
    (hcont : ∀ t < T, Continuous (fun x : Space => f (t, x)))
    (hlim : TendstoLocallyUniformly (fun t x => f (t, x)) L (𝓝[<] T)) :
    Continuous L := by
  apply hlim.continuous
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hcont t ht

/-- The local-uniform hypothesis controls simultaneous motion in time and
space; this is stronger than convergence at each fixed spatial point.
@isnad1 id=tendsto.2h5v.s7.6552ed4a8c75 from=translated src=- shape=b7c73772 vocab=e8af96d7
-/
theorem joint_tendsto_at_boundary {T : ℝ} {f : SpaceTime → V} {L : Space → V}
    (hL : Continuous L)
    (hlim : TendstoLocallyUniformly (fun t x => f (t, x)) L (𝓝[<] T)) (x : Space) :
    Tendsto f (𝓝[openPast T] (T, x)) (𝓝 (L x)) := by
  have ht : Tendsto (fun z : SpaceTime => z.1) (𝓝[openPast T] (T, x)) (𝓝[<] T) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact (continuous_fst.tendsto (T, x)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact hz.1
  have hx : Tendsto (fun z : SpaceTime => z.2) (𝓝[openPast T] (T, x)) (𝓝 x) :=
    (continuous_snd.tendsto (T, x)).mono_left nhdsWithin_le_nhds
  apply tendsto_comp_of_locally_uniform_limit
    (F := fun z : SpaceTime => fun y : Space => f (z.1, y)) hL.continuousAt hx
  intro u hu
  obtain ⟨s, hs, hU⟩ := hlim u hu x
  exact ⟨s, hs, ht.eventually hU⟩

/--
@isnad1 id=continuo.2h5v.s7.3949b4199130 from=translated src=- shape=29581b45 vocab=62043a96
-/
theorem extendTrace_continuousWithinAt_boundary {T : ℝ} {f : SpaceTime → V}
    {L : Space → V} (hL : Continuous L)
    (hlim : TendstoLocallyUniformly (fun t x => f (t, x)) L (𝓝[<] T)) (x : Space) :
    ContinuousWithinAt (extendTrace T f L) (openPast T) (T, x) := by
  change Tendsto (extendTrace T f L) (𝓝[openPast T] (T, x))
    (𝓝 (extendTrace T f L (T, x)))
  rw [extendTrace_at]
  apply (joint_tendsto_at_boundary hL hlim x).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (extendTrace_of_lt hz.1).symm

/-- Every spatial period of the slices passes to the boundary trace.
@isnad1 id=eq.2h6v.s8.e8ada7f2c970 from=translated src=- shape=1de2f28b vocab=006b8754
-/
theorem trace_periodic {T : ℝ} {f : SpaceTime → V} {L : Space → V} (v : Space)
    (hlim : TendstoLocallyUniformly (fun t x => f (t, x)) L (𝓝[<] T))
    (hperiod : ∀ t < T, ∀ x : Space, f (t, x + v) = f (t, x)) (x : Space) :
    L (x + v) = L x := by
  have h₁ := (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ (x + v))
  have h₂ := (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)
  apply tendsto_nhds_unique h₁
  apply h₂.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hperiod t ht x).symm

/--
@isnad1 id=eq.2h7v.s8.78ec0b7f1c73 from=translated src=- shape=d8ff7a92 vocab=4f7c9d1f
-/
theorem extendTrace_periodic {T : ℝ} {f : SpaceTime → V} {L : Space → V} (v : Space)
    (hlim : TendstoLocallyUniformly (fun t x => f (t, x)) L (𝓝[<] T))
    (hperiod : ∀ t < T, ∀ x : Space, f (t, x + v) = f (t, x))
    (t : ℝ) (x : Space) :
    extendTrace T f L (t, x + v) = extendTrace T f L (t, x) := by
  by_cases ht : t < T
  · simp only [extendTrace, ite_eq_left ht]
    exact hperiod t ht x
  · simp only [extendTrace, ite_eq_right ht]
    exact trace_periodic v hlim hperiod x

variable [NormedSpace ℝ V]

/-- A fixed continuous linear map preserves the locally uniform limit.
@isnad1 id=tendstol.1h6v.s8.da5c989ab6e2 from=translated src=- shape=abdc8f02 vocab=49e58935
-/
theorem locallyUniform_linearMap {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {T : ℝ} {f : SpaceTime → V} {L : Space → V} (A : V →L[ℝ] W)
    (hlim : TendstoLocallyUniformly (fun t x => f (t, x)) L (𝓝[<] T)) :
    TendstoLocallyUniformly (fun t x => A (f (t, x))) (fun x => A (L x)) (𝓝[<] T) := by
  intro u hu x
  exact hlim _ (A.uniformContinuous hu) x

/-- The full Frechet derivative extends to the boundary. The proof uses
the mean-value theorem on the convex open past halfspace.
@isnad1 id=hasfderi.6h7v.s11.d86ced0455e7 from=translated src=- shape=dd9da820 vocab=19ea27cf
-/
theorem hasFDerivWithinAt_extendTrace {T : ℝ}
    {f : SpaceTime → V} {f' : SpaceTime → SpaceTime →L[ℝ] V}
    {L : Space → V} {L' : Space → SpaceTime →L[ℝ] V}
    (hderiv : ∀ z : SpaceTime, z.1 < T → HasFDerivAt f (f' z) z)
    (hL : Continuous L) (hL' : Continuous L')
    (hlim : TendstoLocallyUniformly (fun t x => f (t, x)) L (𝓝[<] T))
    (hlim' : TendstoLocallyUniformly (fun t x => f' (t, x)) L' (𝓝[<] T))
    (z : SpaceTime) (hz : z ∈ closedPast T) :
    HasFDerivWithinAt (extendTrace T f L) (extendTrace T f' L' z) (closedPast T) z := by
  rcases z with ⟨t, x⟩
  rcases lt_or_eq_of_le (show t ≤ T from hz.1) with hlt | heq
  · rw [extendTrace_of_lt hlt]
    exact (hasFDerivAt_extendTrace hlt (hderiv (t, x) hlt)).hasFDerivWithinAt
  · subst t
    rw [extendTrace_at]
    have hd : DifferentiableOn ℝ (extendTrace T f L) (openPast T) := by
      intro y hy
      exact (hasFDerivAt_extendTrace hy.1 (hderiv y hy.1)).differentiableAt.differentiableWithinAt
    have hc : ∀ y ∈ closure (openPast T),
        ContinuousWithinAt (extendTrace T f L) (openPast T) y := by
      rintro ⟨s, y⟩ hy
      rw [closure_openPast] at hy
      rcases lt_or_eq_of_le (show s ≤ T from hy.1) with hs | hs
      · exact (hasFDerivAt_extendTrace hs (hderiv (s, y) hs)).continuousAt.continuousWithinAt
      · subst s
        exact extendTrace_continuousWithinAt_boundary hL hlim y
    have hdf : Tendsto (fun y => fderiv ℝ (extendTrace T f L) y)
        (𝓝[openPast T] (T, x)) (𝓝 (L' x)) := by
      apply (joint_tendsto_at_boundary hL' hlim' x).congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hasFDerivAt_extendTrace (L := L) hy.1 (hderiv y hy.1)).fderiv.symm
    simpa only [closure_openPast] using
      hasFDerivWithinAt_closure_of_tendsto_fderiv hd (openPast_convex T)
        (openPast_isOpen T) hc hdf

/-- Extend every actual mixed derivative tensor by its spatial boundary trace.-/
def extendJets (T : ℝ) (J : SpaceTime → FormalMultilinearSeries ℝ SpaceTime V)
    (L : Space → FormalMultilinearSeries ℝ SpaceTime V)
    (z : SpaceTime) : FormalMultilinearSeries ℝ SpaceTime V :=
  fun n => extendTrace T (fun y => J y n) (fun x => L x n) z

/--
@isnad1 id=continuo.2h5v.s11.4d4c3f1683d6 from=translated src=- shape=5cdacf1b vocab=29bdd63a
-/
theorem derivative_trace_continuous {T : ℝ}
    {J : SpaceTime → FormalMultilinearSeries ℝ SpaceTime V}
    {L : Space → FormalMultilinearSeries ℝ SpaceTime V}
    (hderiv : ∀ n : ℕ, ∀ z : SpaceTime, z.1 < T →
      HasFDerivAt (fun y => J y n) (J z (n + 1)).curryLeft z)
    (hlim : ∀ n : ℕ, TendstoLocallyUniformly (fun t x => J (t, x) n)
      (fun x => L x n) (𝓝[<] T)) (n : ℕ) :
    Continuous (fun x => L x n) := by
  apply trace_continuous (T := T) (f := fun z => J z n) (L := fun x => L x n)
    _ (hlim n)
  intro t ht
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (hderiv n (t, x) ht).continuousAt.comp
    (continuous_const.prodMk continuous_id).continuousAt

/-- All tensor derivatives remain compatible after taking boundary limits.
This is an actual `HasFDerivWithinAt` statement on the closed halfspace.
@isnad1 id=hasfderi.3h6v.s12.9bc275451ad4 from=translated src=- shape=402f1e86 vocab=b9a987d5
-/
theorem extendedJets_hasFDerivWithinAt {T : ℝ}
    {J : SpaceTime → FormalMultilinearSeries ℝ SpaceTime V}
    {L : Space → FormalMultilinearSeries ℝ SpaceTime V}
    (hderiv : ∀ n : ℕ, ∀ z : SpaceTime, z.1 < T →
      HasFDerivAt (fun y => J y n) (J z (n + 1)).curryLeft z)
    (hlim : ∀ n : ℕ, TendstoLocallyUniformly (fun t x => J (t, x) n)
      (fun x => L x n) (𝓝[<] T)) (n : ℕ) (z : SpaceTime)
    (hz : z ∈ closedPast T) :
    HasFDerivWithinAt (fun y => extendJets T J L y n)
      (extendJets T J L z (n + 1)).curryLeft (closedPast T) z := by
  let A : (SpaceTime[×(n + 1)]→L[ℝ] V) →L[ℝ]
      (SpaceTime →L[ℝ] (SpaceTime[×n]→L[ℝ] V)) :=
    (continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (n + 1) => SpaceTime) V).toContinuousLinearEquiv.toContinuousLinearMap
  have hLC : Continuous (fun x => (L x (n + 1)).curryLeft) :=
    A.continuous.comp (derivative_trace_continuous hderiv hlim (n + 1))
  have hlimC : TendstoLocallyUniformly (fun t x => (J (t, x) (n + 1)).curryLeft)
      (fun x => (L x (n + 1)).curryLeft) (𝓝[<] T) := by
    intro u hu x
    exact hlim (n + 1) _ (A.uniformContinuous hu) x
  have h := hasFDerivWithinAt_extendTrace (T := T) (f := fun z => J z n)
    (f' := fun z => (J z (n + 1)).curryLeft)
    (L := fun x => L x n) (L' := fun x => (L x (n + 1)).curryLeft) (hderiv n)
    (derivative_trace_continuous hderiv hlim n) hLC (hlim n) hlimC z hz
  unfold extendJets extendTrace
  unfold extendTrace at h
  split_ifs at h ⊢ <;> exact h

/-- The limiting derivative tensors form the actual smooth Taylor family
of the extended field. All fields of this predicate are proved.
@isnad1 id=hasftayl.3h5v.s11.3a0c6ea295a5 from=translated src=- shape=34925337 vocab=4c804fd2
-/
theorem hasFTaylorSeriesUpToOn_extension {T : ℝ} {f : SpaceTime → V}
    {J : SpaceTime → FormalMultilinearSeries ℝ SpaceTime V}
    {L : Space → FormalMultilinearSeries ℝ SpaceTime V}
    (hzero : ∀ z : SpaceTime, z.1 < T → (J z 0).curry0 = f z)
    (hderiv : ∀ n : ℕ, ∀ z : SpaceTime, z.1 < T →
      HasFDerivAt (fun y => J y n) (J z (n + 1)).curryLeft z)
    (hlim : ∀ n : ℕ, TendstoLocallyUniformly (fun t x => J (t, x) n)
      (fun x => L x n) (𝓝[<] T)) :
    HasFTaylorSeriesUpToOn ∞ (extendTrace T f (fun x => (L x 0).curry0))
      (extendJets T J L) (closedPast T) := by
  constructor
  · intro z hz
    by_cases hzt : z.1 < T
    · simpa only [extendJets, extendTrace, ite_eq_left hzt] using hzero z hzt
    · simp only [extendJets, extendTrace, ite_eq_right hzt]
  · intro n hn z hz
    exact extendedJets_hasFDerivWithinAt hderiv hlim n z hz
  · intro n hn z hz
    exact (extendedJets_hasFDerivWithinAt hderiv hlim n z hz).continuousWithinAt

/-- Main joint endpoint theorem: local-uniform limits of every compatible
full Frechet derivative imply joint `C∞` regularity on the closed past.
@isnad1 id=contdiff.3h5v.s11.b66848e62868 from=translated src=- shape=4f370bab vocab=91f76cf2
-/
theorem contDiffOn_joint_extension {T : ℝ} {f : SpaceTime → V}
    {J : SpaceTime → FormalMultilinearSeries ℝ SpaceTime V}
    {L : Space → FormalMultilinearSeries ℝ SpaceTime V}
    (hzero : ∀ z : SpaceTime, z.1 < T → (J z 0).curry0 = f z)
    (hderiv : ∀ n : ℕ, ∀ z : SpaceTime, z.1 < T →
      HasFDerivAt (fun y => J y n) (J z (n + 1)).curryLeft z)
    (hlim : ∀ n : ℕ, TendstoLocallyUniformly (fun t x => J (t, x) n)
      (fun x => L x n) (𝓝[<] T)) :
    ContDiffOn ℝ ∞ (extendTrace T f (fun x => (L x 0).curry0)) (closedPast T) :=
  (hasFTaylorSeriesUpToOn_extension hzero hderiv hlim).contDiffOn

/-- The limit tensors are the genuine mixed derivative jets of the extension.
@isnad1 id=eq.4h7v.s12.3d4ea8cb53e8 from=translated src=- shape=c01d0b71 vocab=a5b229c8
-/
theorem iteratedFDerivWithin_extension {T : ℝ} {f : SpaceTime → V}
    {J : SpaceTime → FormalMultilinearSeries ℝ SpaceTime V}
    {L : Space → FormalMultilinearSeries ℝ SpaceTime V}
    (hzero : ∀ z : SpaceTime, z.1 < T → (J z 0).curry0 = f z)
    (hderiv : ∀ n : ℕ, ∀ z : SpaceTime, z.1 < T →
      HasFDerivAt (fun y => J y n) (J z (n + 1)).curryLeft z)
    (hlim : ∀ n : ℕ, TendstoLocallyUniformly (fun t x => J (t, x) n)
      (fun x => L x n) (𝓝[<] T)) (n : ℕ) (z : SpaceTime)
    (hz : z ∈ closedPast T) :
    iteratedFDerivWithin ℝ n (extendTrace T f (fun x => (L x 0).curry0))
      (closedPast T) z = extendJets T J L z n := by
  have h := hasFTaylorSeriesUpToOn_extension hzero hderiv hlim
  exact (h.eq_iteratedFDerivWithin_of_uniqueDiffOn
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n).le (closedPast_uniqueDiff T) hz).symm

/--
@isnad1 id=eq.3h7v.s12.f44747439044 from=translated src=- shape=ff471933 vocab=4e215fd5
-/
theorem boundary_jets_eq_limits {T : ℝ} {f : SpaceTime → V}
    {J : SpaceTime → FormalMultilinearSeries ℝ SpaceTime V}
    {L : Space → FormalMultilinearSeries ℝ SpaceTime V}
    (hzero : ∀ z : SpaceTime, z.1 < T → (J z 0).curry0 = f z)
    (hderiv : ∀ n : ℕ, ∀ z : SpaceTime, z.1 < T →
      HasFDerivAt (fun y => J y n) (J z (n + 1)).curryLeft z)
    (hlim : ∀ n : ℕ, TendstoLocallyUniformly (fun t x => J (t, x) n)
      (fun x => L x n) (𝓝[<] T)) (n : ℕ) (x : Space) :
    iteratedFDerivWithin ℝ n (extendTrace T f (fun y => (L y 0).curry0))
      (closedPast T) (T, x) = L x n := by
  rw [iteratedFDerivWithin_extension hzero hderiv hlim n (T, x) ⟨le_refl T, mem_univ x⟩]
  exact extendTrace_at T _ _ x

/-- Every extended mixed-derivative tensor is itself jointly smooth.
@isnad1 id=contdiff.2h5v.s12.09817b38543b from=translated src=- shape=9eb80a7a vocab=de70248b
-/
theorem extendedJets_contDiffOn {T : ℝ}
    {J : SpaceTime → FormalMultilinearSeries ℝ SpaceTime V}
    {L : Space → FormalMultilinearSeries ℝ SpaceTime V}
    (hderiv : ∀ n : ℕ, ∀ z : SpaceTime, z.1 < T →
      HasFDerivAt (fun y => J y n) (J z (n + 1)).curryLeft z)
    (hlim : ∀ n : ℕ, TendstoLocallyUniformly (fun t x => J (t, x) n)
      (fun x => L x n) (𝓝[<] T)) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun z => extendJets T J L z n) (closedPast T) := by
  have hfinite : ∀ m n : ℕ,
      ContDiffOn ℝ (m : WithTop ℕ∞) (fun z => extendJets T J L z n) (closedPast T) := by
    intro m
    induction m with
    | zero =>
      intro n
      apply contDiffOn_zero.mpr
      intro z hz
      exact (extendedJets_hasFDerivWithinAt hderiv hlim n z hz).continuousWithinAt
    | succ m ih =>
      intro n
      let A : (SpaceTime[×(n + 1)]→L[ℝ] V) →L[ℝ]
          (SpaceTime →L[ℝ] (SpaceTime[×n]→L[ℝ] V)) :=
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => SpaceTime) V).toContinuousLinearEquiv.toContinuousLinearMap
      have hA : ContDiff ℝ (m : WithTop ℕ∞) A :=
        ContinuousLinearMap.contDiff (𝕜 := ℝ)
          (E := SpaceTime[×(n + 1)]→L[ℝ] V)
          (F := SpaceTime →L[ℝ] (SpaceTime[×n]→L[ℝ] V)) A
      have hd : ContDiffOn ℝ (m : WithTop ℕ∞)
          (fun z => (extendJets T J L z (n + 1)).curryLeft) (closedPast T) := by
        exact hA.comp_contDiffOn (ih (n + 1))
      have hsucc : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1)
          (fun z => extendJets T J L z n) (closedPast T) := by
        apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (closedPast_uniqueDiff T)).mpr
        refine ⟨by simp, ?_⟩
        exact ⟨_, hd, fun z hz => extendedJets_hasFDerivWithinAt hderiv hlim n z hz⟩
      simpa only [Nat.cast_add, Nat.cast_one] using hsucc
  exact contDiffOn_infty.mpr (fun m => hfinite m n)

/-- The boundary limits are smooth spatial coefficient functions, as required
for a spatial Taylor--Borel construction. This regularity is derived.
@isnad1 id=contdiff.2h5v.s11.e0b756ffdf71 from=translated src=- shape=ff32bd16 vocab=a3ad084b
-/
theorem boundary_tensors_contDiff {T : ℝ}
    {J : SpaceTime → FormalMultilinearSeries ℝ SpaceTime V}
    {L : Space → FormalMultilinearSeries ℝ SpaceTime V}
    (hderiv : ∀ n : ℕ, ∀ z : SpaceTime, z.1 < T →
      HasFDerivAt (fun y => J y n) (J z (n + 1)).curryLeft z)
    (hlim : ∀ n : ℕ, TendstoLocallyUniformly (fun t x => J (t, x) n)
      (fun x => L x n) (𝓝[<] T)) (n : ℕ) :
    ContDiff ℝ ∞ (fun x => L x n) := by
  have h := (extendedJets_contDiffOn hderiv hlim n).comp_contDiff
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun x : Space => (T, x)))
    (fun x => show (T, x) ∈ closedPast T from ⟨le_refl T, mem_univ x⟩)
  simpa only [Function.comp_def, extendJets, extendTrace_at] using h

/--
@isnad1 id=tendstol.2h5v.s10.596d64b6f21e from=translated src=- shape=546008e2 vocab=312f7ae5
-/
theorem field_locallyUniform_limit {T : ℝ} {f : SpaceTime → V}
    {J : SpaceTime → FormalMultilinearSeries ℝ SpaceTime V}
    {L : Space → FormalMultilinearSeries ℝ SpaceTime V}
    (hzero : ∀ z : SpaceTime, z.1 < T → (J z 0).curry0 = f z)
    (hlim : TendstoLocallyUniformly (fun t x => J (t, x) 0)
      (fun x => L x 0) (𝓝[<] T)) :
    TendstoLocallyUniformly (fun t x => f (t, x)) (fun x => (L x 0).curry0) (𝓝[<] T) := by
  let A : (SpaceTime[×0]→L[ℝ] V) →L[ℝ] V :=
    (continuousMultilinearCurryFin0 ℝ SpaceTime V).toContinuousLinearEquiv.toContinuousLinearMap
  intro u hu x
  obtain ⟨s, hs, hU⟩ := hlim _ (A.uniformContinuous hu) x
  refine ⟨s, hs, ?_⟩
  filter_upwards [hU, self_mem_nhdsWithin] with t ht htime y hy
  rw [← hzero (t, y) htime]
  exact ht y hy

/-- Unit spatial periods are retained by the constructed endpoint extension.
@isnad1 id=unitspat.3h5v.s10.b88e298d7d7c from=translated src=- shape=a3cf6798 vocab=93538afa
-/
theorem unit_periods_joint_extension {T : ℝ} {f : SpaceTime → V}
    {J : SpaceTime → FormalMultilinearSeries ℝ SpaceTime V}
    {L : Space → FormalMultilinearSeries ℝ SpaceTime V}
    (hzero : ∀ z : SpaceTime, z.1 < T → (J z 0).curry0 = f z)
    (hlim : TendstoLocallyUniformly (fun t x => J (t, x) 0)
      (fun x => L x 0) (𝓝[<] T))
    (hperiod : ProblemStatement.UnitSpatialPeriodsOn (Iio T) f) :
    ProblemStatement.UnitSpatialPeriodsOn univ
      (extendTrace T f (fun x => (L x 0).curry0)) := by
  intro t ht x i
  exact extendTrace_periodic (ProblemStatement.coordinateVector i)
    (field_locallyUniform_limit hzero hlim) (fun s hs y => hperiod s hs y i) t x

/-- A constructive endpoint extension theorem with exact full boundary jets.
@isnad1 id=ex.3h5v.s12.6a10ad000d2d from=translated src=- shape=07577079 vocab=8914ab14
-/
theorem exists_joint_endpoint_extension {T : ℝ} {f : SpaceTime → V}
    {J : SpaceTime → FormalMultilinearSeries ℝ SpaceTime V}
    {L : Space → FormalMultilinearSeries ℝ SpaceTime V}
    (hzero : ∀ z : SpaceTime, z.1 < T → (J z 0).curry0 = f z)
    (hderiv : ∀ n : ℕ, ∀ z : SpaceTime, z.1 < T →
      HasFDerivAt (fun y => J y n) (J z (n + 1)).curryLeft z)
    (hlim : ∀ n : ℕ, TendstoLocallyUniformly (fun t x => J (t, x) n)
      (fun x => L x n) (𝓝[<] T)) :
    ∃ g : SpaceTime → V, EqOn g f (openPast T) ∧ ContDiffOn ℝ ∞ g (closedPast T) ∧
      ∀ n : ℕ, ∀ x : Space, iteratedFDerivWithin ℝ n g (closedPast T) (T, x) = L x n := by
  exact ⟨extendTrace T f (fun x => (L x 0).curry0), fun z hz => extendTrace_of_lt hz.1,
    contDiffOn_joint_extension hzero hderiv hlim, boundary_jets_eq_limits hzero hderiv hlim⟩

end Normed

end NavierStokes.SpacetimeEndpoint
