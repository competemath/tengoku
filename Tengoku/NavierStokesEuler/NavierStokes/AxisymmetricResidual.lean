import Tengoku.NavierStokesEuler.NavierStokes.AxisymmetricFields
import Tengoku.Seed.Tactic.Ring

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-!
# Cartesian Navier--Stokes residual in regular axisymmetric coordinates

Every derivative below is an ordinary Fréchet derivative. The coordinate is
`s=(x₀²+x₁²)/2`, so none of the formulas divide by the cylindrical radius.
-/

noncomputable section

namespace NavierStokes.AxisymmetricResidual

open ProblemStatement AxisymmetricFields
open scoped BigOperators ContDiff

def pack (a b c : ℝ) : Space :=
  a • coordinateVector 0 + b • coordinateVector 1 + c • coordinateVector 2

/--
@isnad1 id=eq.0h3v.s6.7f5b4eed0c1e from=translated src=- shape=db5df322 vocab=2f28c8bc
-/
@[simp] theorem pack_zero (a b c : ℝ) : pack a b c 0 = a := by
  simp [pack, coordinateVector]
/--
@isnad1 id=eq.0h3v.s6.abad8a8dd683 from=translated src=- shape=52c74cbd vocab=2f28c8bc
-/
@[simp] theorem pack_one (a b c : ℝ) : pack a b c 1 = b := by
  simp [pack, coordinateVector]
/--
@isnad1 id=eq.0h3v.s6.9f8a56229a79 from=translated src=- shape=44fa4b40 vocab=2f28c8bc
-/
@[simp] theorem pack_two (a b c : ℝ) : pack a b c 2 = c := by
  simp [pack, coordinateVector]

def packDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c : E →L[ℝ] ℝ) : E →L[ℝ] Space :=
  a.smulRight (coordinateVector 0) + b.smulRight (coordinateVector 1) +
    c.smulRight (coordinateVector 2)

/--
@isnad1 id=eq.0h5v.s9.8ec96fa051d8 from=translated src=- shape=902845c9 vocab=9eca27bb
-/
@[simp] theorem packDerivative_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c : E →L[ℝ] ℝ) (v : E) : packDerivative a b c v = pack (a v) (b v) (c v) := rfl

/--
@isnad1 id=hasfderi.3h8v.s8.61100658362f from=translated src=- shape=87d8fc12 vocab=c5b601b6
-/
theorem hasFDerivAt_pack {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : E → ℝ} {da db dc : E →L[ℝ] ℝ} {x : E}
    (ha : HasFDerivAt a da x) (hb : HasFDerivAt b db x) (hc : HasFDerivAt c dc x) :
    HasFDerivAt (fun y => pack (a y) (b y) (c y)) (packDerivative da db dc) x :=
  ((ha.smul_const _).add (hb.smul_const _)).add (hc.smul_const _)

/--
@isnad1 id=eq.3h6v.s10.40400297ee66 from=translated src=- shape=de334252 vocab=9bbdd795
-/
theorem fderiv_pack_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : E → ℝ} {x : E} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (hc : DifferentiableAt ℝ c x) (v : E) :
    fderiv ℝ (fun y => pack (a y) (b y) (c y)) x v =
      pack (fderiv ℝ a x v) (fderiv ℝ b x v) (fderiv ℝ c x v) := by
  rw [(hasFDerivAt_pack ha.hasFDerivAt hb.hasFDerivAt hc.hasFDerivAt).fderiv]
  rfl

def direction (g : Space → ℝ) (i : Fin 3) (x : Space) : ℝ :=
  fderiv ℝ g x (coordinateVector i)

def scalarLaplacian (g : Space → ℝ) (x : Space) : ℝ :=
  ∑ i : Fin 3, direction (fun y => direction g i y) i x

def vectorLaplacian (g : Space → Space) (x : Space) : Space :=
  ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ g y (coordinateVector i)) x (coordinateVector i)

/--
@isnad1 id=contdiff.2h4v.s8.bbe970cb0aa5 from=translated src=- shape=2b5f5b97 vocab=e130df59
-/
theorem contDiff_direction {g : Space → ℝ} {m n : WithTop ℕ∞}
    (hg : ContDiff ℝ n g) (hmn : m + 1 ≤ n) (i : Fin 3) :
    ContDiff ℝ m (fun x => direction g i x) :=
  (hg.fderiv_right hmn).clm_apply contDiff_const

/--
@isnad1 id=eq.2h4v.s9.8911c0f588fd from=translated src=- shape=7052bca0 vocab=baa2db77
-/
theorem direction_add {a b : Space → ℝ} (ha : Differentiable ℝ a)
    (hb : Differentiable ℝ b) (i : Fin 3) (x : Space) :
    direction (fun y => a y + b y) i x = direction a i x + direction b i x := by
  unfold direction
  rw [fderiv_fun_add (ha x) (hb x)]
  rfl

/--
@isnad1 id=eq.2h4v.s9.b9dc6e50b72e from=translated src=- shape=7052bca0 vocab=27cc520f
-/
theorem direction_sub {a b : Space → ℝ} (ha : Differentiable ℝ a)
    (hb : Differentiable ℝ b) (i : Fin 3) (x : Space) :
    direction (fun y => a y - b y) i x = direction a i x - direction b i x := by
  unfold direction
  rw [fderiv_fun_sub (ha x) (hb x)]
  rfl

/--
@isnad1 id=eq.0h3v.s5.5fd48490101a from=translated src=- shape=d344e716 vocab=a112e1f0
-/
theorem direction_neg (a : Space → ℝ) (i : Fin 3) (x : Space) :
    direction (fun y => -a y) i x = -direction a i x := by
  simp [direction]

/--
@isnad1 id=eq.2h3v.s8.a96c1ea60caa from=translated src=- shape=0f136b78 vocab=67e2f4b1
-/
theorem scalarLaplacian_add {a b : Space → ℝ} (ha : ContDiff ℝ 2 a)
    (hb : ContDiff ℝ 2 b) (x : Space) :
    scalarLaplacian (fun y => a y + b y) x = scalarLaplacian a x + scalarLaplacian b x := by
  unfold scalarLaplacian
  simp_rw [direction_add (ha.differentiable (by norm_num)) (hb.differentiable (by norm_num))]
  simp_rw [direction_add
    ((contDiff_direction ha (m := 1) (by norm_num) _).differentiable (by norm_num))
    ((contDiff_direction hb (m := 1) (by norm_num) _).differentiable (by norm_num))]
  exact Finset.sum_add_distrib

/--
@isnad1 id=eq.2h3v.s8.f539b00d028c from=translated src=- shape=0f136b78 vocab=4b079f60
-/
theorem scalarLaplacian_sub {a b : Space → ℝ} (ha : ContDiff ℝ 2 a)
    (hb : ContDiff ℝ 2 b) (x : Space) :
    scalarLaplacian (fun y => a y - b y) x = scalarLaplacian a x - scalarLaplacian b x := by
  unfold scalarLaplacian
  simp_rw [direction_sub (ha.differentiable (by norm_num)) (hb.differentiable (by norm_num))]
  simp_rw [direction_sub
    ((contDiff_direction ha (m := 1) (by norm_num) _).differentiable (by norm_num))
    ((contDiff_direction hb (m := 1) (by norm_num) _).differentiable (by norm_num))]
  simp only [Finset.sum_sub_distrib]

/--
@isnad1 id=eq.0h2v.s4.7d30ec154da0 from=translated src=- shape=a25ccca8 vocab=793ad822
-/
theorem scalarLaplacian_neg (a : Space → ℝ) (x : Space) :
    scalarLaplacian (fun y => -a y) x = -scalarLaplacian a x := by
  simp only [scalarLaplacian, direction_neg, Finset.sum_neg_distrib]

/--
@isnad1 id=eq.1h4v.s8.c282ac2f9044 from=translated src=- shape=a9d460a0 vocab=f0ad8b66
-/
theorem direction_coord_mul {g : Space → ℝ} (hg : Differentiable ℝ g)
    (i j : Fin 3) (x : Space) :
    direction (fun y => y i * g y) j x =
      (coordinateVector j) i * g x + x i * direction g j x := by
  unfold direction
  change (fderiv ℝ (fun y => projection i y * g y) x) (coordinateVector j) = _
  rw [fderiv_fun_mul (projection i).differentiableAt (hg x)]
  simp
  ring

/--
@isnad1 id=eq.1h4v.s8.906523b8dc14 from=translated src=- shape=ce013c57 vocab=133313d1
-/
theorem second_direction_coord_mul {g : Space → ℝ} (hg : ContDiff ℝ 2 g)
    (i j : Fin 3) (x : Space) :
    direction (fun y => direction (fun z => z i * g z) j y) j x =
      2 * (coordinateVector j) i * direction g j x +
        x i * direction (fun y => direction g j y) j x := by
  have hd := hg.differentiable (by norm_num)
  have hdg := (contDiff_direction hg (m := 1) (by norm_num) j).differentiable (by norm_num)
  simp_rw [direction_coord_mul hd i j]
  change (fderiv ℝ (fun y => (coordinateVector j) i * g y +
    projection i y * direction g j y) x) (coordinateVector j) = _
  rw [fderiv_fun_add ((hd x).const_mul ((coordinateVector j) i))
    ((projection i).differentiableAt.fun_mul (hdg x))]
  rw [fderiv_const_mul (hd x), fderiv_fun_mul (projection i).differentiableAt (hdg x)]
  simp [direction]
  ring

/--
@isnad1 id=eq.1h3v.s8.3dba37de9d42 from=translated src=- shape=0ebc003a vocab=b7ad6bf2
-/
theorem scalarLaplacian_coord_mul {g : Space → ℝ} (hg : ContDiff ℝ 2 g)
    (i : Fin 3) (x : Space) :
    scalarLaplacian (fun y => y i * g y) x =
      x i * scalarLaplacian g x + 2 * direction g i x := by
  unfold scalarLaplacian
  simp_rw [second_direction_coord_mul hg]
  fin_cases i <;> simp [Fin.sum_univ_three, coordinateVector] <;> ring

/--
@isnad1 id=eq.3h4v.s8.15630e5b9e2f from=translated src=- shape=9bf2e7ab vocab=2cecc2c4
-/
theorem vectorLaplacian_pack {a b c : Space → ℝ}
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (hc : ContDiff ℝ 2 c) (x : Space) :
    vectorLaplacian (fun y => pack (a y) (b y) (c y)) x =
      pack (scalarLaplacian a x) (scalarLaplacian b x) (scalarLaplacian c x) := by
  unfold vectorLaplacian
  simp_rw [fderiv_pack_apply (ha.differentiable (by norm_num) _)
    (hb.differentiable (by norm_num) _) (hc.differentiable (by norm_num) _)]
  change (∑ i : Fin 3, fderiv ℝ (fun y => pack (direction a i y) (direction b i y)
    (direction c i y)) x (coordinateVector i)) = _
  simp_rw [fderiv_pack_apply
    ((contDiff_direction ha (m := 1) (by norm_num) _).differentiable (by norm_num) x)
    ((contDiff_direction hb (m := 1) (by norm_num) _).differentiable (by norm_num) x)
    ((contDiff_direction hc (m := 1) (by norm_num) _).differentiable (by norm_num) x)]
  simp only [scalarLaplacian, direction, pack, Finset.sum_add_distrib, ← Finset.sum_smul]

def lift (G : Profile) (t : ℝ) (x : Space) : ℝ := G (profilePoint t x)

/-- Joint differentiability is needed only along the spatial slice being evaluated.-/
def SliceDifferentiable (G : Profile) (t : ℝ) : Prop :=
  ∀ x : Space, DifferentiableAt ℝ G (profilePoint t x)

/-- No smooth extension across the singular time is required by this hypothesis.-/
def SliceC2 (G : Profile) (t : ℝ) : Prop :=
  ∀ x : Space, ContDiffAt ℝ 2 G (profilePoint t x)

/--
@isnad1 id=slicedif.1h2v.s3.54255cc8171a from=translated src=- shape=6ef4b4a0 vocab=fd3442e5
-/
theorem SliceC2.differentiable {G : Profile} {t : ℝ} (hG : SliceC2 G t) :
    SliceDifferentiable G t := fun x => (hG x).differentiableAt (by norm_num)

/--
@isnad1 id=slicec2.2h3v.s7.bd62cb3a1032 from=translated src=- shape=be33401c vocab=e53e23b0
-/
theorem sliceC2_of_contDiffOn {G : Profile} {times : Set ℝ} {t : ℝ}
    (hG : ContDiffOn ℝ 2 G (times ×ˢ (Set.univ : Set (ℝ × ℝ))))
    (ht : times ∈ nhds t) : SliceC2 G t := by
  intro x
  exact hG.contDiffAt (prod_mem_nhds ht Filter.univ_mem)

/--
@isnad1 id=contdiff.1h2v.s7.de13b3bd8e0c from=translated src=- shape=22f5457a vocab=7bdefe82
-/
theorem contDiff_lift_slice {G : Profile} {t : ℝ} (hG : SliceC2 G t) :
    ContDiff ℝ 2 (lift G t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (hG x).comp x (contDiff_profilePoint_slice t).contDiffAt

def partialT (G : Profile) (p : ProfilePoint) : ℝ := fderiv ℝ G p (1, (0, 0))
def laplaceScalar (G : Profile) (p : ProfilePoint) : ℝ :=
  2 * p.2.1 * partialS (partialS G) p + 2 * partialS G p + partialZ (partialZ G) p
def laplaceWeighted (G : Profile) (p : ProfilePoint) : ℝ :=
  2 * p.2.1 * partialS (partialS G) p + 4 * partialS G p + partialZ (partialZ G) p

/--
@isnad1 id=contdiff.1h3v.s7.2552b9ff0d66 from=translated src=- shape=9eafaf38 vocab=7ff7f35d
-/
theorem contDiff_lift {G : Profile} {n : WithTop ℕ∞} (hG : ContDiff ℝ n G) (t : ℝ) :
    ContDiff ℝ n (lift G t) := hG.comp (contDiff_profilePoint_slice t)

/--
@isnad1 id=contdiff.2h3v.s7.8b59c8060df5 from=translated src=- shape=6a8b2fe9 vocab=31e1bc7b
-/
theorem contDiff_partialS {G : Profile} {m n : WithTop ℕ∞}
    (hG : ContDiff ℝ n G) (hmn : m + 1 ≤ n) : ContDiff ℝ m (partialS G) :=
  (hG.fderiv_right hmn).clm_apply contDiff_const

/--
@isnad1 id=contdiff.2h3v.s7.466c649818e0 from=translated src=- shape=6a8b2fe9 vocab=cc017c4c
-/
theorem contDiff_partialZ {G : Profile} {m n : WithTop ℕ∞}
    (hG : ContDiff ℝ n G) (hmn : m + 1 ≤ n) : ContDiff ℝ m (partialZ G) :=
  (hG.fderiv_right hmn).clm_apply contDiff_const

/--
@isnad1 id=eq.1h4v.s10.043041b05be8 from=translated src=- shape=e41d1e2e vocab=e8a33f40
-/
theorem fderiv_lift_apply {G : Profile} {t : ℝ} (hG : SliceDifferentiable G t)
    (x v : Space) : fderiv ℝ (lift G t) x v =
      (x 0 * v 0 + x 1 * v 1) * partialS G (profilePoint t x) +
        v 2 * partialZ G (profilePoint t x) := by
  change (fderiv ℝ (fun y => G (profilePoint t y)) x) v = _
  rw [(hasFDerivAt_profile_composition G t x (hG _)).fderiv]
  exact profileDerivative_apply G t x v

/--
@isnad1 id=eq.1h3v.s7.84e24f07844a from=translated src=- shape=93dc34f9 vocab=b5954e46
-/
theorem direction_lift_zero {G : Profile} {t : ℝ} (hG : SliceDifferentiable G t) (x : Space) :
    direction (lift G t) 0 x = x 0 * lift (partialS G) t x := by
  unfold direction
  rw [fderiv_lift_apply hG]
  simp [coordinateVector, lift]

/--
@isnad1 id=eq.1h3v.s7.8d53f6972674 from=translated src=- shape=93dc34f9 vocab=b5954e46
-/
theorem direction_lift_one {G : Profile} {t : ℝ} (hG : SliceDifferentiable G t) (x : Space) :
    direction (lift G t) 1 x = x 1 * lift (partialS G) t x := by
  unfold direction
  rw [fderiv_lift_apply hG]
  simp [coordinateVector, lift]

/--
@isnad1 id=eq.1h3v.s5.f9ad47707ae2 from=translated src=- shape=b73beaf2 vocab=abaaef7c
-/
theorem direction_lift_two {G : Profile} {t : ℝ} (hG : SliceDifferentiable G t) (x : Space) :
    direction (lift G t) 2 x = lift (partialZ G) t x := by
  unfold direction
  rw [fderiv_lift_apply hG]
  simp [coordinateVector, lift]

/--
@isnad1 id=eq.1h3v.s4.057e3d0bcf5a from=translated src=- shape=db50faff vocab=34bbf33e
-/
theorem scalarLaplacian_lift {G : Profile} {t : ℝ} (hG : SliceC2 G t) (x : Space) :
    scalarLaplacian (lift G t) x = laplaceScalar G (profilePoint t x) := by
  have hd := hG.differentiable
  have hs : SliceDifferentiable (partialS G) t := fun x =>
    (((hG x).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hz : SliceDifferentiable (partialZ G) t := fun x =>
    (((hG x).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hls : Differentiable ℝ (lift (partialS G) t) :=
    fun x => (hs x).comp x ((contDiff_profilePoint_slice t (n := 1)).differentiable (by norm_num) x)
  unfold scalarLaplacian
  rw [Fin.sum_univ_three]
  simp_rw [direction_lift_zero hd, direction_lift_one hd, direction_lift_two hd]
  rw [direction_coord_mul hls, direction_coord_mul hls]
  rw [direction_lift_zero hs, direction_lift_one hs, direction_lift_two hz]
  simp [coordinateVector, lift, laplaceScalar, profilePoint, radialEnergy]
  ring

/--
@isnad1 id=eq.1h3v.s8.4870d9809ea7 from=translated src=- shape=4d9b6ac0 vocab=ef762874
-/
theorem scalarLaplacian_weighted_zero {G : Profile} {t : ℝ} (hG : SliceC2 G t) (x : Space) :
    scalarLaplacian (fun y => y 0 * lift G t y) x =
      x 0 * laplaceWeighted G (profilePoint t x) := by
  rw [scalarLaplacian_coord_mul (contDiff_lift_slice hG), scalarLaplacian_lift hG,
    direction_lift_zero hG.differentiable]
  unfold lift laplaceScalar laplaceWeighted
  ring

/--
@isnad1 id=eq.1h3v.s8.8d8889232d4e from=translated src=- shape=4d9b6ac0 vocab=ef762874
-/
theorem scalarLaplacian_weighted_one {G : Profile} {t : ℝ} (hG : SliceC2 G t) (x : Space) :
    scalarLaplacian (fun y => y 1 * lift G t y) x =
      x 1 * laplaceWeighted G (profilePoint t x) := by
  rw [scalarLaplacian_coord_mul (contDiff_lift_slice hG), scalarLaplacian_lift hG,
    direction_lift_one hG.differentiable]
  unfold lift laplaceScalar laplaceWeighted
  ring

def componentX (B F : Profile) (t : ℝ) (x : Space) : ℝ :=
  -(x 0 * lift B t x + x 1 * lift F t x)
def componentY (B F : Profile) (t : ℝ) (x : Space) : ℝ :=
  x 0 * lift F t x - x 1 * lift B t x

/-- Convention: radial velocity `-r B`, angular velocity `r F`, axial velocity `U`.-/
def velocity (B F U : Profile) : VelocityField :=
  fun w => pack (componentX B F w.1 w.2) (componentY B F w.1 w.2) (lift U w.1 w.2)
def pressure (P : Profile) : PressureField := fun w => lift P w.1 w.2

def velocityJacobian (B F U : Profile) (t : ℝ) (x : Space) : Space →L[ℝ] Space :=
  packDerivative
    (-(x 0 • profileDerivative B t x + lift B t x • projection 0 +
      (x 1 • profileDerivative F t x + lift F t x • projection 1)))
    ((x 0 • profileDerivative F t x + lift F t x • projection 0) -
      (x 1 • profileDerivative B t x + lift B t x • projection 1))
    (profileDerivative U t x)

/--
@isnad1 id=hasfderi.3h5v.s8.619799ee23f8 from=translated src=- shape=102fa6ce vocab=b627c1b8
-/
theorem hasFDerivAt_velocity {B F U : Profile} {t : ℝ}
    (hB : SliceDifferentiable B t) (hF : SliceDifferentiable F t)
    (hU : SliceDifferentiable U t) (x : Space) :
    HasFDerivAt (fun y => velocity B F U (t, y)) (velocityJacobian B F U t x) x := by
  have hb := hasFDerivAt_profile_composition B t x (hB x)
  have hf := hasFDerivAt_profile_composition F t x (hF x)
  have hu := hasFDerivAt_profile_composition U t x (hU x)
  exact hasFDerivAt_pack
    ((((projection 0).hasFDerivAt.mul hb).add ((projection 1).hasFDerivAt.mul hf)).neg)
    (((projection 0).hasFDerivAt.mul hf).sub ((projection 1).hasFDerivAt.mul hb)) hu

def advectionRadial (B F U : Profile) (p : ProfilePoint) : ℝ :=
  (B p) ^ 2 - (F p) ^ 2 + 2 * p.2.1 * B p * partialS B p - U p * partialZ B p
def advectionAngular (B F U : Profile) (p : ProfilePoint) : ℝ :=
  2 * B p * F p + 2 * p.2.1 * B p * partialS F p - U p * partialZ F p
def advectionAxial (B U : Profile) (p : ProfilePoint) : ℝ :=
  -2 * p.2.1 * B p * partialS U p + U p * partialZ U p

/--
@isnad1 id=eq.3h5v.s9.3576c354784d from=translated src=- shape=7cf9ceef vocab=91b5076f
-/
theorem advection_velocity {B F U : Profile} {t : ℝ}
    (hB : SliceDifferentiable B t) (hF : SliceDifferentiable F t)
    (hU : SliceDifferentiable U t) (x : Space) :
    advection (velocity B F U) t x =
      pack (x 0 * advectionRadial B F U (profilePoint t x) +
        x 1 * advectionAngular B F U (profilePoint t x))
      (x 1 * advectionRadial B F U (profilePoint t x) -
        x 0 * advectionAngular B F U (profilePoint t x))
      (advectionAxial B U (profilePoint t x)) := by
  change (fderiv ℝ (fun y => velocity B F U (t, y)) x) (velocity B F U (t, x)) = _
  rw [(hasFDerivAt_velocity hB hF hU x).fderiv]
  simp only [velocityJacobian, packDerivative_apply]
  ext i
  fin_cases i <;> simp [profileDerivative_apply, velocity, componentX, componentY, lift,
    advectionRadial, advectionAngular, advectionAxial, profilePoint, radialEnergy,
    pack, coordinateVector] <;> ring

/--
@isnad1 id=eq.3h5v.s6.f070da296b31 from=translated src=- shape=757cc09e vocab=0b782768
-/
theorem divergence_velocity {B F U : Profile} {t : ℝ}
    (hB : SliceDifferentiable B t) (hF : SliceDifferentiable F t)
    (hU : SliceDifferentiable U t) (x : Space) :
    spatialDivergence (velocity B F U) t x =
      partialZ U (profilePoint t x) - 2 * B (profilePoint t x) -
        2 * radialEnergy x * partialS B (profilePoint t x) := by
  unfold spatialDivergence spatialDerivative
  rw [(hasFDerivAt_velocity hB hF hU x).fderiv, Fin.sum_univ_three]
  simp [velocityJacobian, packDerivative_apply, profileDerivative_apply,
    coordinateVector, profilePoint, radialEnergy, lift]
  ring

/--
@isnad1 id=eq.3h5v.s9.49464acac2ba from=translated src=- shape=e04088e7 vocab=990293c2
-/
theorem spatialLaplacian_velocity {B F U : Profile} {t : ℝ}
    (hB : SliceC2 B t) (hF : SliceC2 F t) (hU : SliceC2 U t) (x : Space) :
    spatialLaplacian (velocity B F U) t x =
      pack (-x 0 * laplaceWeighted B (profilePoint t x) -
        x 1 * laplaceWeighted F (profilePoint t x))
      (-x 1 * laplaceWeighted B (profilePoint t x) +
        x 0 * laplaceWeighted F (profilePoint t x))
      (laplaceScalar U (profilePoint t x)) := by
  have hb := contDiff_lift_slice hB
  have hf := contDiff_lift_slice hF
  have hu := contDiff_lift_slice hU
  have h0b : ContDiff ℝ 2 (fun y : Space => y 0 * lift B t y) := (projection 0).contDiff.mul hb
  have h1b : ContDiff ℝ 2 (fun y : Space => y 1 * lift B t y) := (projection 1).contDiff.mul hb
  have h0f : ContDiff ℝ 2 (fun y : Space => y 0 * lift F t y) := (projection 0).contDiff.mul hf
  have h1f : ContDiff ℝ 2 (fun y : Space => y 1 * lift F t y) := (projection 1).contDiff.mul hf
  have hx : ContDiff ℝ 2 (componentX B F t) := (h0b.add h1f).neg
  have hy : ContDiff ℝ 2 (componentY B F t) := h0f.sub h1b
  change vectorLaplacian (fun y => pack (componentX B F t y) (componentY B F t y)
    (lift U t y)) x = _
  rw [vectorLaplacian_pack hx hy hu]
  unfold componentX componentY
  rw [scalarLaplacian_neg, scalarLaplacian_add h0b h1f, scalarLaplacian_sub h0f h1b]
  rw [scalarLaplacian_weighted_zero hB, scalarLaplacian_weighted_one hF,
    scalarLaplacian_weighted_zero hF, scalarLaplacian_weighted_one hB, scalarLaplacian_lift hU]
  ext i
  fin_cases i <;> simp [pack, coordinateVector] <;> ring

/--
@isnad1 id=eq.1h3v.s8.c03e10296a3b from=translated src=- shape=7b555d1f vocab=69b0da89
-/
theorem pressureGradient_pressure {P : Profile} {t : ℝ}
    (hP : SliceDifferentiable P t) (x : Space) :
    pressureGradient (pressure P) t x =
      pack (x 0 * partialS P (profilePoint t x)) (x 1 * partialS P (profilePoint t x))
        (partialZ P (profilePoint t x)) := by
  change (∑ i : Fin 3, fderiv ℝ (lift P t) x (coordinateVector i) • coordinateVector i) = _
  simp_rw [fderiv_lift_apply hP]
  rw [Fin.sum_univ_three]
  simp [pack, coordinateVector]

def timeProfileJacobian : ℝ →L[ℝ] ProfilePoint :=
  (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ × ℝ)
def timeProfileDerivative (G : Profile) (p : ProfilePoint) : ℝ →L[ℝ] ℝ :=
  (fderiv ℝ G p).comp timeProfileJacobian

/--
@isnad1 id=eq.0h2v.s6.9aab0aa17cfc from=translated src=- shape=b483cdba vocab=2b3197b7
-/
@[simp] theorem timeProfileDerivative_one (G : Profile) (p : ProfilePoint) :
    timeProfileDerivative G p 1 = partialT G p := rfl

/--
@isnad1 id=hasfderi.1h3v.s5.b051ad945772 from=translated src=- shape=fe748cd4 vocab=376fb00d
-/
theorem hasFDerivAt_time_lift {G : Profile} {t : ℝ} (hG : SliceDifferentiable G t) (x : Space) :
    HasFDerivAt (fun s => lift G s x) (timeProfileDerivative G (profilePoint t x)) t := by
  have hp : HasFDerivAt (fun s => profilePoint s x) timeProfileJacobian t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const (radialEnergy x, x 2) t)
  exact (hG x).hasFDerivAt.comp t hp

/--
@isnad1 id=eq.3h5v.s9.e2e6c6ae2667 from=translated src=- shape=16e3c271 vocab=9c4cf39f
-/
theorem temporalDerivative_velocity {B F U : Profile} {t : ℝ}
    (hB : SliceDifferentiable B t) (hF : SliceDifferentiable F t)
    (hU : SliceDifferentiable U t) (x : Space) :
    temporalDerivative (velocity B F U) t x =
      pack (-x 0 * partialT B (profilePoint t x) - x 1 * partialT F (profilePoint t x))
        (-x 1 * partialT B (profilePoint t x) + x 0 * partialT F (profilePoint t x))
        (partialT U (profilePoint t x)) := by
  have hb := hasFDerivAt_time_lift hB x
  have hf := hasFDerivAt_time_lift hF x
  have hu := hasFDerivAt_time_lift hU x
  have hv := hasFDerivAt_pack (((hb.const_mul (x 0)).fun_add (hf.const_mul (x 1))).fun_neg)
    ((hf.const_mul (x 0)).fun_sub (hb.const_mul (x 1))) hu
  change (fderiv ℝ (fun s => pack (-(x 0 * lift B s x + x 1 * lift F s x))
    (x 0 * lift F s x - x 1 * lift B s x) (lift U s x)) t) 1 = _
  rw [hv.fderiv]
  simp
  ext i
  fin_cases i <;> simp [pack, coordinateVector] <;> ring

def residualRadial (B F U P : Profile) (p : ProfilePoint) : ℝ :=
  -partialT B p + advectionRadial B F U p + laplaceWeighted B p + partialS P p
def residualAngular (B F U : Profile) (p : ProfilePoint) : ℝ :=
  -partialT F p + advectionAngular B F U p + laplaceWeighted F p
def residualAxial (B U P : Profile) (p : ProfilePoint) : ℝ :=
  partialT U p + advectionAxial B U p - laplaceScalar U p + partialZ P p

/-- Exact physical Navier--Stokes residual, at viscosity one, including radial,
angular, and axial viscosity. Its hypotheses need no continuation past time `t`.
@isnad1 id=eq.4h6v.s9.c573744feaf7 from=translated src=- shape=aa58007c vocab=17f02be2
-/
theorem navierStokesResidual_velocity {B F U P : Profile} {t : ℝ}
    (hB : SliceC2 B t) (hF : SliceC2 F t) (hU : SliceC2 U t)
    (hP : SliceDifferentiable P t) (x : Space) :
    navierStokesResidual (velocity B F U) (pressure P) t x =
      pack (x 0 * residualRadial B F U P (profilePoint t x) +
        x 1 * residualAngular B F U (profilePoint t x))
      (x 1 * residualRadial B F U P (profilePoint t x) -
        x 0 * residualAngular B F U (profilePoint t x))
      (residualAxial B U P (profilePoint t x)) := by
  unfold navierStokesResidual
  rw [temporalDerivative_velocity hB.differentiable hF.differentiable hU.differentiable,
    advection_velocity hB.differentiable hF.differentiable hU.differentiable,
    spatialLaplacian_velocity hB hF hU, pressureGradient_pressure hP]
  ext i
  fin_cases i <;> simp [pack, coordinateVector,
    residualRadial, residualAngular, residualAxial] <;> ring

/--
@isnad1 id=eq.6h6v.s8.6d285db01141 from=translated src=- shape=ee8414ac vocab=1ca5f997
-/
theorem navierStokesResidual_on_axis {B F U P : Profile} {t : ℝ}
    (hB : SliceC2 B t) (hF : SliceC2 F t) (hU : SliceC2 U t)
    (hP : SliceDifferentiable P t) (x : Space) (hx0 : x 0 = 0) (hx1 : x 1 = 0) :
    navierStokesResidual (velocity B F U) (pressure P) t x =
      residualAxial B U P (t, (0, x 2)) • coordinateVector 2 := by
  rw [navierStokesResidual_velocity hB hF hU hP]
  simp [pack, hx0, hx1, profilePoint, radialEnergy]

/-- The three explicit coefficient equations imply the actual Cartesian PDE.
@isnad1 id=eq.7h6v.s7.d7c07baf0650 from=translated src=- shape=87e56703 vocab=020341b1
-/
theorem navierStokesResidual_eq_zero {B F U P : Profile} {t : ℝ}
    (hB : SliceC2 B t) (hF : SliceC2 F t) (hU : SliceC2 U t)
    (hP : SliceDifferentiable P t) (x : Space)
    (hr : residualRadial B F U P (profilePoint t x) = 0)
    (ha : residualAngular B F U (profilePoint t x) = 0)
    (hz : residualAxial B U P (profilePoint t x) = 0) :
    navierStokesResidual (velocity B F U) (pressure P) t x = 0 := by
  rw [navierStokesResidual_velocity hB hF hU hP]
  simp [hr, ha, hz, pack]

def fromPotentialB (H : Profile) (p : ProfilePoint) : ℝ := partialZ H p / 2
def fromPotentialF (K : Profile) (p : ProfilePoint) : ℝ := -partialS K p
def fromPotentialU (H : Profile) (p : ProfilePoint) : ℝ := H p + p.2.1 * partialS H p

/-- Connect the residual convention to the already constructed curl field.
@isnad1 id=eq.2h4v.s8.401a86ecd33a from=translated src=- shape=bab44b2e vocab=2419ceed
-/
theorem velocity_from_potential_at (H K : Profile) (t : ℝ) (x : Space)
    (hH : DifferentiableAt ℝ H (profilePoint t x))
    (hK : DifferentiableAt ℝ K (profilePoint t x)) :
    AxisymmetricFields.velocity H K (t, x) =
      velocity (fromPotentialB H) (fromPotentialF K) (fromPotentialU H) (t, x) := by
  ext i
  fin_cases i
  · change AxisymmetricFields.velocity H K (t, x) 0 = _
    rw [AxisymmetricFields.velocity_zero H K t x hH hK]
    simp [velocity, componentX, lift, fromPotentialB, fromPotentialF]
    ring
  · change AxisymmetricFields.velocity H K (t, x) 1 = _
    rw [AxisymmetricFields.velocity_one H K t x hH hK]
    simp [velocity, componentY, lift, fromPotentialB, fromPotentialF]
    ring
  · change AxisymmetricFields.velocity H K (t, x) 2 = _
    rw [AxisymmetricFields.velocity_two H K t x hH hK]
    simp [velocity, lift, fromPotentialU, profilePoint]

/--
@isnad1 id=eq.2h2v.s8.c4bf8745f119 from=translated src=- shape=61b6b5f7 vocab=231e7ae4
-/
theorem velocity_from_potential {H K : Profile}
    (hH : Differentiable ℝ H) (hK : Differentiable ℝ K) :
    AxisymmetricFields.velocity H K =
      velocity (fromPotentialB H) (fromPotentialF K) (fromPotentialU H) := by
  funext w
  exact velocity_from_potential_at H K w.1 w.2 (hH _) (hK _)

/--
@isnad1 id=eq.4h5v.s6.e6c326df717e from=translated src=- shape=3963762a vocab=ffe7c2fc
-/
theorem divergence_velocity_eq_zero {B F U : Profile} {t : ℝ}
    (hB : SliceDifferentiable B t) (hF : SliceDifferentiable F t)
    (hU : SliceDifferentiable U t) (x : Space)
    (h : partialZ U (profilePoint t x) =
      2 * B (profilePoint t x) + 2 * radialEnergy x * partialS B (profilePoint t x)) :
    spatialDivergence (velocity B F U) t x = 0 := by
  rw [divergence_velocity hB hF hU, h]
  ring

end NavierStokes.AxisymmetricResidual
