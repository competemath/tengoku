import Tengoku

namespace OAI

/-!
# Leading components of locally nilpotent derivations

This module supplies the graded-algebra mechanism used in §5 of the
source.  Integer degrees are allowed, including negative degrees.
-/

noncomputable section

namespace StableCoordinate
namespace LeadingComponent

open DirectSum

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]

/-- Projection to one homogeneous component, regarded as an endomorphism.-/
abbrev proj (i : ℤ) : A →ₗ[k] A := GradedAlgebra.proj 𝒜 i

/--
@isnad1 id=mem.0h5v.s8.d1178f82cda4 from=translated src=- shape=9c537b6f vocab=1ba8114e
-/
@[simp] theorem proj_mem (i : ℤ) (x : A) : proj 𝒜 i x ∈ 𝒜 i :=
  (DirectSum.decompose 𝒜 x i).property

/--
@isnad1 id=eq.1h5v.s8.f81510dc8f9a from=translated src=- shape=903820f0 vocab=1ba8114e
-/
theorem proj_of_mem {x : A} {i : ℤ} (hx : x ∈ 𝒜 i) : proj 𝒜 i x = x :=
  DirectSum.decompose_of_mem_same 𝒜 hx

/--
@isnad1 id=eq.2h6v.s8.3a58edac8de9 from=translated src=- shape=d6097304 vocab=1ba8114e
-/
theorem proj_of_mem_ne {x : A} {i j : ℤ} (hx : x ∈ 𝒜 i) (hij : i ≠ j) :
    proj 𝒜 j x = 0 :=
  DirectSum.decompose_of_mem_ne 𝒜 hx hij

/--
@isnad1 id=eq.1h7v.s8.a59e65552793 from=translated src=- shape=c31260e2 vocab=0729036a
-/
theorem proj_mul_left {x y : A} {i j : ℤ} (hx : x ∈ 𝒜 i) :
    proj 𝒜 (i + j) (x * y) = x * proj 𝒜 j y :=
  DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 hx

/-- The part of a linear map that raises homogeneous degree by exactly `m`.-/
def componentLinear (D : A →ₗ[k] A) (m : ℤ) : A →ₗ[k] A :=
  (DirectSum.toModule k ℤ A fun i =>
    (proj 𝒜 (i + m)).comp (D.comp (𝒜 i).subtype)).comp
      (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

/--
@isnad1 id=eq.1h7v.s9.2175dec8b7a1 from=translated src=- shape=2ff38cb6 vocab=77b021d5
-/
theorem componentLinear_of_mem (D : A →ₗ[k] A) (m : ℤ)
    {i : ℤ} {x : A} (hx : x ∈ 𝒜 i) :
    componentLinear 𝒜 D m x = proj 𝒜 (i + m) (D x) := by
  let x' : 𝒜 i := ⟨x, hx⟩
  change componentLinear 𝒜 D m (x' : A) = _
  simp only [componentLinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof,
    Submodule.subtype_apply]
  rfl

/--
@isnad1 id=mem.1h7v.s8.19fa0e74a02b from=translated src=- shape=c9f28ec6 vocab=e93b955b
-/
theorem componentLinear_mem (D : A →ₗ[k] A) (m : ℤ)
    {i : ℤ} {x : A} (hx : x ∈ 𝒜 i) :
    componentLinear 𝒜 D m x ∈ 𝒜 (i + m) := by
  rw [componentLinear_of_mem 𝒜 D m hx]
  exact proj_mem 𝒜 _ _

/--
@isnad1 id=eq.0h5v.s8.966ad51d3ca0 from=translated src=- shape=22f9c445 vocab=8bcfdc72
-/
theorem componentLinear_one (D : Derivation k A A) (m : ℤ) :
    componentLinear 𝒜 D.toLinearMap m 1 = 0 := by
  rw [componentLinear_of_mem 𝒜 _ m (SetLike.GradedOne.one_mem (A := 𝒜))]
  change proj 𝒜 (0 + m) (D 1) = 0
  rw [Derivation.map_one_eq_zero, map_zero]

/--
@isnad1 id=eq.0h7v.s9.fc582d6deabe from=translated src=- shape=53edcafe vocab=abce079b
-/
theorem componentLinear_mul (D : Derivation k A A) (m : ℤ) (x y : A) :
    componentLinear 𝒜 D.toLinearMap m (x * y) =
      x * componentLinear 𝒜 D.toLinearMap m y +
      y * componentLinear 𝒜 D.toLinearMap m x := by
  let E := componentLinear 𝒜 D.toLinearMap m
  change E (x * y) = x * E y + y * E x
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous x =>
    induction y using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | homogeneous y =>
      obtain ⟨x, hx⟩ := x
      obtain ⟨y, hy⟩ := y
      dsimp only at *
      dsimp only [E]
      rw [componentLinear_of_mem 𝒜 _ m (SetLike.GradedMul.mul_mem hx hy),
        componentLinear_of_mem 𝒜 _ m hx, componentLinear_of_mem 𝒜 _ m hy]
      change proj 𝒜 _ (D (x * y)) = _
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add]
      have h₁ : ∀ i j : ℤ, i + j + m = i + (j + m) := by omega
      have h₂ : ∀ i j : ℤ, i + j + m = j + (i + m) := by omega
      rw [h₁, proj_mul_left 𝒜 hx]
      congr 1
      rw [← h₁, h₂, proj_mul_left 𝒜 hy]
      rfl
    | add y z hy hz => simp only [mul_add, map_add, hy, hz]; ring
  | add x z hx hz => simp only [add_mul, map_add, hx, hz]; ring

/-- Every homogeneous degree-shift component of a derivation is itself a derivation.-/
def component (D : Derivation k A A) (m : ℤ) : Derivation k A A where
  toLinearMap := componentLinear 𝒜 D.toLinearMap m
  map_one_eq_zero' := componentLinear_one 𝒜 D m
  leibniz' x y := by
    simpa only [smul_eq_mul] using componentLinear_mul 𝒜 D m x y

/--
@isnad1 id=eq.0h6v.s8.c60cb0e96614 from=translated src=- shape=b29caafe vocab=7a820e6f
-/
@[simp] theorem component_apply (D : Derivation k A A) (m : ℤ) (x : A) :
    component 𝒜 D m x = componentLinear 𝒜 D.toLinearMap m x := rfl

/--
@isnad1 id=eq.1h7v.s9.c984229da1f0 from=translated src=- shape=0a45c296 vocab=3da4ab95
-/
theorem component_of_mem (D : Derivation k A A) (m : ℤ)
    {i : ℤ} {x : A} (hx : x ∈ 𝒜 i) :
    component 𝒜 D m x = proj 𝒜 (i + m) (D x) :=
  componentLinear_of_mem 𝒜 D.toLinearMap m hx

/--
@isnad1 id=mem.1h7v.s8.b0ac5e4cf884 from=translated src=- shape=5b1826d8 vocab=57bed6a2
-/
theorem component_mem (D : Derivation k A A) (m : ℤ)
    {i : ℤ} {x : A} (hx : x ∈ 𝒜 i) :
    component 𝒜 D m x ∈ 𝒜 (i + m) :=
  componentLinear_mem 𝒜 D.toLinearMap m hx

/-- Every homogeneous component above degree `d` vanishes.-/
def DegreeLE (d : ℤ) (x : A) : Prop :=
  ∀ j : ℤ, d < j → proj 𝒜 j x = 0

/--
@isnad1 id=degreele.1h5v.s7.8f81346975fd from=translated src=- shape=a069a77e vocab=7c7c4b73
-/
theorem degreeLE_of_mem {i : ℤ} {x : A} (hx : x ∈ 𝒜 i) :
    DegreeLE 𝒜 i x := by
  intro j hj
  exact proj_of_mem_ne 𝒜 hx (ne_of_lt hj)

/--
@isnad1 id=degreele.0h4v.s6.2670d21c0647 from=translated src=- shape=f8e50c0e vocab=92bf977c
-/
theorem degreeLE_zero (i : ℤ) : DegreeLE 𝒜 i (0 : A) := by
  intro j _
  exact map_zero _

/--
@isnad1 id=le.2h6v.s7.9660496f2214 from=translated src=- shape=faf72036 vocab=c0811b11
-/
theorem le_of_proj_ne_zero_of_degreeLE {d : ℤ} {x : A}
    (hx : DegreeLE 𝒜 d x) {i : ℤ}
    (hi : proj 𝒜 i x ≠ 0) : i ≤ d := by
  by_contra h
  exact hi (hx i (lt_of_not_ge h))

/-- A map's degree shift is bounded above by `m`.  This does not require
lower bounds and therefore applies to the source's integer gradings.-/
def HasShiftLE (D : A →ₗ[k] A) (m : ℤ) : Prop :=
  ∀ (i : ℤ) (x : A), x ∈ 𝒜 i → DegreeLE 𝒜 (i + m) (D x)

/--
@isnad1 id=degreele.2h7v.s8.ae78b852cca0 from=translated src=- shape=8823446d vocab=639a25ef
-/
theorem degreeLE_map (D : A →ₗ[k] A) {m d : ℤ}
    (hD : HasShiftLE 𝒜 D m) {x : A} (hx : DegreeLE 𝒜 d x) :
    DegreeLE 𝒜 (d + m) (D x) := by
  classical
  intro j hj
  have hsum : ∑ i ∈ (DirectSum.decompose 𝒜 x).support, proj 𝒜 i x = x :=
    DirectSum.sum_support_decompose 𝒜 x
  rw [← hsum, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hid := le_of_proj_ne_zero_of_degreeLE 𝒜 hx ((GradedAlgebra.mem_support_iff 𝒜 x i).mp hi)
  exact hD i (proj 𝒜 i x) (proj_mem 𝒜 i x) j (by omega)

/-- At the degree bound, only the top input component can contribute to
the top output component.
@isnad1 id=eq.2h7v.s9.ab69ba1e1974 from=translated src=- shape=515d155b vocab=7eba26da
-/
theorem top_projection_map (D : A →ₗ[k] A) {m d : ℤ}
    (hD : HasShiftLE 𝒜 D m) {x : A} (hx : DegreeLE 𝒜 d x) :
    proj 𝒜 (d + m) (D x) = componentLinear 𝒜 D m (proj 𝒜 d x) := by
  classical
  rw [componentLinear_of_mem 𝒜 D m (proj_mem 𝒜 d x)]
  have hsum : ∑ i ∈ (DirectSum.decompose 𝒜 x).support, proj 𝒜 i x = x :=
    DirectSum.sum_support_decompose 𝒜 x
  conv_lhs => rw [← hsum, map_sum, map_sum]
  apply Finset.sum_eq_single d
  · intro i hi hid
    have hle := le_of_proj_ne_zero_of_degreeLE 𝒜 hx ((GradedAlgebra.mem_support_iff 𝒜 x i).mp hi)
    exact hD i (proj 𝒜 i x) (proj_mem 𝒜 i x) (d + m) (by omega)
  · intro hd
    have hzero : proj 𝒜 d x = 0 := by
      by_contra hne
      exact hd ((GradedAlgebra.mem_support_iff 𝒜 x d).mpr hne)
    simp only [hzero, map_zero]

/--
@isnad1 id=degreele.2h8v.s8.9eef3ce191cc from=translated src=- shape=a8a1e9c0 vocab=9406d331
-/
theorem degreeLE_iterate (D : A →ₗ[k] A) {m i : ℤ}
    (hD : HasShiftLE 𝒜 D m) {x : A} (hx : x ∈ 𝒜 i) (n : ℕ) :
    DegreeLE 𝒜 (i + (n : ℤ) * m) ((D : A → A)^[n] x) := by
  induction n with
  | zero => simpa using degreeLE_of_mem 𝒜 hx
  | succ n hn =>
    rw [Function.iterate_succ_apply']
    convert degreeLE_map 𝒜 D hD hn using 1
    push_cast
    ring

/-- The highest possible homogeneous component of every iterate equals
the corresponding iterate of the leading component.
@isnad1 id=eq.2h8v.s9.d0b22e20a708 from=translated src=- shape=9d7fdb25 vocab=17a5802a
-/
theorem top_projection_iterate (D : A →ₗ[k] A) {m i : ℤ}
    (hD : HasShiftLE 𝒜 D m) {x : A} (hx : x ∈ 𝒜 i) (n : ℕ) :
    proj 𝒜 (i + (n : ℤ) * m) ((D : A → A)^[n] x) =
      ((componentLinear 𝒜 D m : A → A)^[n] x) := by
  induction n with
  | zero => simpa using proj_of_mem 𝒜 hx
  | succ n hn =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hindex : i + ((n + 1 : ℕ) : ℤ) * m = (i + (n : ℤ) * m) + m := by
      push_cast
      ring
    rw [hindex, top_projection_map 𝒜 D hD (degreeLE_iterate 𝒜 D hD hx n), hn]

/--
@isnad1 id=eq.0h4v.s7.1dffa74b4c5c from=translated src=- shape=3c0d53cf vocab=67c2ab50
-/
theorem iterate_linear_zero (D : A →ₗ[k] A) (n : ℕ) :
    (D : A → A)^[n] 0 = 0 := by
  rw [← pow_apply_eq_iterate]
  exact map_zero _

/--
@isnad1 id=eq.0h6v.s9.de5dd4db0fbb from=translated src=- shape=6e13d26a vocab=466b8e62
-/
theorem iterate_linear_add (D : A →ₗ[k] A) (n : ℕ) (x y : A) :
    (D : A → A)^[n] (x + y) = (D : A → A)^[n] x + (D : A → A)^[n] y := by
  simp only [← pow_apply_eq_iterate, map_add]

/--
@isnad1 id=ex.2h5v.s9.093ad1749164 from=translated src=- shape=139f3dd2 vocab=466b8e62
-/
theorem eventually_zero_add (D : A →ₗ[k] A) {x y : A}
    (hx : ∃ n : ℕ, (D : A → A)^[n] x = 0)
    (hy : ∃ n : ℕ, (D : A → A)^[n] y = 0) :
    ∃ n : ℕ, (D : A → A)^[n] (x + y) = 0 := by
  obtain ⟨nx, hx⟩ := hx
  obtain ⟨ny, hy⟩ := hy
  refine ⟨nx + ny, ?_⟩
  rw [iterate_linear_add]
  have hx' : (D : A → A)^[nx + ny] x = 0 := by
    rw [Nat.add_comm, Function.iterate_add_apply, hx, iterate_linear_zero]
  have hy' : (D : A → A)^[nx + ny] y = 0 := by
    rw [Function.iterate_add_apply, hy, iterate_linear_zero]
  rw [hx', hy', zero_add]

/-- Taking the highest allowed shift preserves local nilpotence.  No
sign assumption on `m`, no field hypothesis, and no characteristic
hypothesis are needed for this linear-algebra fact.
@isnad1 id=ex.2h6v.s8.86bd5c1e34af from=translated src=- shape=79d165f7 vocab=13bfbab3
-/
theorem locallyNilpotent_componentLinear (D : A →ₗ[k] A) {m : ℤ}
    (hD : HasShiftLE 𝒜 D m)
    (hln : ∀ x : A, ∃ n : ℕ, (D : A → A)^[n] x = 0) :
    ∀ x : A, ∃ n : ℕ, ((componentLinear 𝒜 D m : A → A)^[n] x) = 0 := by
  intro x
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => exact ⟨0, rfl⟩
  | homogeneous x =>
    obtain ⟨n, hn⟩ := hln x
    refine ⟨n, ?_⟩
    rw [← top_projection_iterate 𝒜 D hD x.property n, hn, map_zero]
  | add x y hx hy =>
    exact eventually_zero_add (componentLinear 𝒜 D m) hx hy

/-- The leading homogeneous component of a locally nilpotent derivation
is locally nilpotent, provided no component has larger degree shift.
@isnad1 id=ex.2h6v.s8.299b08240936 from=translated src=- shape=492b0272 vocab=b8ba707d
-/
theorem locallyNilpotent_component (D : Derivation k A A) {m : ℤ}
    (hD : HasShiftLE 𝒜 D.toLinearMap m)
    (hln : ∀ x : A, ∃ n : ℕ, (D : A → A)^[n] x = 0) :
    ∀ x : A, ∃ n : ℕ, ((component 𝒜 D m : A → A)^[n] x) = 0 :=
  locallyNilpotent_componentLinear 𝒜 D.toLinearMap hD hln

/-- A component is nonzero as soon as its value is nonzero on one
homogeneous element.
@isnad1 id=ne.2h7v.s9.f1df6fe634cb from=translated src=- shape=9a8f195d vocab=3da4ab95
-/
theorem component_ne_zero (D : Derivation k A A) (m : ℤ)
    {i : ℤ} {x : A} (hx : x ∈ 𝒜 i) (hDx : proj 𝒜 (i + m) (D x) ≠ 0) :
    component 𝒜 D m ≠ 0 := by
  intro h
  have heq : component 𝒜 D m x = 0 := by rw [h]; rfl
  rw [component_of_mem 𝒜 D m hx] at heq
  exact hDx heq

/-- Every component annihilates any homogeneous element annihilated by
the original derivation.
@isnad1 id=eq.2h7v.s8.4e5b2da6b3ca from=translated src=- shape=3f1ed7cc vocab=9987750e
-/
theorem component_eq_zero_of_eq_zero (D : Derivation k A A) (m : ℤ)
    {i : ℤ} {x : A} (hx : x ∈ 𝒜 i) (hDx : D x = 0) :
    component 𝒜 D m x = 0 := by
  rw [component_of_mem 𝒜 D m hx, hDx, map_zero]

/-- If a derivation kills a sum with two distinct homogeneous degrees,
its leading component kills the higher-degree summand.  This is used with
`a³*b` of degree `-1` and `a²*u²-d²` of degree `2`.
@isnad1 id=eq.5h9v.s9.2a0c870f8250 from=translated src=- shape=d93d24ca vocab=6c2a9261
-/
theorem component_high_term_eq_zero (D : Derivation k A A) {m : ℤ}
    (hD : HasShiftLE 𝒜 D.toLinearMap m)
    {i j : ℤ} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j)
    (hij : i < j) (hxy : D (x + y) = 0) : component 𝒜 D m y = 0 := by
  have hxzero : proj 𝒜 (j + m) (D x) = 0 :=
    hD i x hx (j + m) (by omega)
  have heq := congrArg (proj 𝒜 (j + m)) hxy
  rw [map_add, map_add, map_zero, hxzero, zero_add] at heq
  rw [component_of_mem 𝒜 D m hy]
  exact heq

/--
@isnad1 id=eq.0h6v.s11.7c79014df9de from=translated src=- shape=4a6bef20 vocab=35626df8
-/
theorem componentLinear_eq_sum [DecidableEq A] (D : A →ₗ[k] A) (m : ℤ) (x : A) :
    componentLinear 𝒜 D m x =
      ∑ i ∈ (DirectSum.decompose 𝒜 x).support, proj 𝒜 (i + m) (D (proj 𝒜 i x)) := by
  classical
  have hsum : ∑ i ∈ (DirectSum.decompose 𝒜 x).support, proj 𝒜 i x = x :=
    DirectSum.sum_support_decompose 𝒜 x
  conv_lhs => rw [← hsum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact componentLinear_of_mem 𝒜 D m (proj_mem 𝒜 i x)

/-- A homogeneous component preserves any submodule that is preserved
by the original map and by all grading projections.
@isnad1 id=mem.3h7v.s10.cb314a54d744 from=translated src=- shape=526731ed vocab=606072a8
-/
theorem componentLinear_preserves (D : A →ₗ[k] A) (m : ℤ) (S : Submodule k A)
    (hS : ∀ (i : ℤ) (x : A), x ∈ S → proj 𝒜 i x ∈ S)
    (hD : ∀ x : A, x ∈ S → D x ∈ S) {x : A} (hx : x ∈ S) :
    componentLinear 𝒜 D m x ∈ S := by
  classical
  rw [componentLinear_eq_sum]
  apply Submodule.sum_mem
  intro i _
  exact hS (i + m) _ (hD _ (hS i x hx))

/-- Commuting gradings preserve one another's homogeneous submodules.
@isnad1 id=mem.2h7v.s9.e66c9c55ec71 from=translated src=- shape=8ab0494e vocab=1ba8114e
-/
theorem projection_preserves_of_commute
    (ℬ : ℤ → Submodule k A) [GradedAlgebra ℬ]
    (hcomm : ∀ (i j : ℤ) (x : A),
      proj 𝒜 i (proj ℬ j x) = proj ℬ j (proj 𝒜 i x))
    {i j : ℤ} {x : A} (hx : x ∈ ℬ j) : proj 𝒜 i x ∈ ℬ j := by
  rw [← proj_of_mem ℬ hx, hcomm]
  exact proj_mem ℬ j _

/-- Taking an auxiliary-degree component preserves a compatible second
grading whenever the original derivation preserves that grading.
@isnad1 id=mem.3h8v.s10.fc0413b03642 from=translated src=- shape=56db6006 vocab=711bc15c
-/
theorem component_preserves_compatible_grading
    (ℬ : ℤ → Submodule k A) [GradedAlgebra ℬ]
    (hcomm : ∀ (i j : ℤ) (x : A),
      proj 𝒜 i (proj ℬ j x) = proj ℬ j (proj 𝒜 i x))
    (D : Derivation k A A) (m : ℤ)
    (hD : ∀ (j : ℤ) (x : A), x ∈ ℬ j → D x ∈ ℬ j)
    {j : ℤ} {x : A} (hx : x ∈ ℬ j) : component 𝒜 D m x ∈ ℬ j := by
  apply componentLinear_preserves 𝒜 D.toLinearMap m (ℬ j)
  · intro i x hx
    exact projection_preserves_of_commute 𝒜 ℬ hcomm hx
  · exact hD j
  · exact hx

end LeadingComponent
end StableCoordinate

end

end OAI
