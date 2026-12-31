import Tengoku

namespace OAI

/-!
# Integer filtration degree and initial forms

Section 3 uses an exhaustive separated increasing filtration indexed by all
integers, including negative integers.  These generic lemmas prove that every
nonzero element has a least layer and that its image modulo the preceding layer
is nonzero.  They do not assume any coordinate obstruction or associated-graded
presentation.
-/

namespace StableCoordinate
namespace IntegerFiltration

/-- The integer degree is the infimum of the layers containing an element.
The lemmas below show that for a nonzero element this infimum is attained.-/
noncomputable def degree {A : Type*} (F : ℤ → Set A) (x : A) : ℤ :=
  sInf {d : ℤ | x ∈ F d}

/-- A least layer computes the filtration degree.
@isnad1 id=eq.2h4v.s5.4351426dfaee from=translated src=- shape=124aa814 vocab=e6f97ee9
-/
theorem degree_eq_of_least {A : Type*} (F : ℤ → Set A) {x : A} {d : ℤ}
    (hd : x ∈ F d) (hleast : ∀ e : ℤ, x ∈ F e → d ≤ e) :
    degree F x = d := by
  exact IsLeast.csInf_eq ⟨hd, hleast⟩

section LeastDegree

variable {A : Type*} [Zero A]

/-- An exhaustive separated increasing integer filtration gives every nonzero
object a genuine least degree, not merely an infimum or a natural-number degree.
@isnad1 id=ex.4h3v.s6.700645722764 from=translated src=- shape=7522b56e vocab=cd89beef
-/
theorem exists_least_index (F : ℤ → Set A) (hmono : Monotone F)
    (hexhaustive : ∀ x : A, ∃ d : ℤ, x ∈ F d)
    (hseparated : ∀ x : A, (∀ d : ℤ, x ∈ F d) → x = 0)
    {x : A} (hx : x ≠ 0) :
    ∃ d : ℤ, x ∈ F d ∧ ∀ e : ℤ, x ∈ F e → d ≤ e := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : ℤ, x ∉ F b := by
    by_contra habs
    push Not at habs
    exact hx (hseparated x habs)
  apply Int.exists_least_of_bdd _ (hexhaustive x)
  refine ⟨b + 1, fun e he => ?_⟩
  have hnot : ¬ e ≤ b := fun heb => hb (hmono heb he)
  omega

/-- In particular the initial form of a nonzero element is represented in one
layer but not the preceding layer.
@isnad1 id=ex.4h3v.s6.f33f578345fb from=translated src=- shape=10767d03 vocab=7bd47f47
-/
theorem exists_initial_index (F : ℤ → Set A) (hmono : Monotone F)
    (hexhaustive : ∀ x : A, ∃ d : ℤ, x ∈ F d)
    (hseparated : ∀ x : A, (∀ d : ℤ, x ∈ F d) → x = 0)
    {x : A} (hx : x ≠ 0) :
    ∃ d : ℤ, x ∈ F d ∧ x ∉ F (d - 1) := by
  obtain ⟨d, hd, hleast⟩ := exists_least_index F hmono hexhaustive hseparated hx
  refine ⟨d, hd, fun hprev => ?_⟩
  have := hleast (d - 1) hprev
  omega

omit [Zero A] in
/-- Such an initial index is unique.
@isnad1 id=eq.5h5v.s6.d31bc5612ee0 from=translated src=- shape=0fd37504 vocab=291f7a44
-/
theorem initial_index_unique (F : ℤ → Set A) (hmono : Monotone F)
    {x : A} {d e : ℤ} (hd : x ∈ F d) (hd' : x ∉ F (d - 1))
    (he : x ∈ F e) (he' : x ∉ F (e - 1)) : d = e := by
  have hde : d ≤ e := by
    by_contra h
    exact hd' (hmono (by omega : e ≤ d - 1) he)
  have hed : e ≤ d := by
    by_contra h
    exact he' (hmono (by omega : d ≤ e - 1) hd)
  exact le_antisymm hde hed

/-- The degree of a nonzero element is an attained least index.
@isnad1 id=and.4h3v.s6.c192bcc8ee97 from=translated src=- shape=2b80afc8 vocab=f5a2b85a
-/
theorem degree_spec (F : ℤ → Set A) (hmono : Monotone F)
    (hexhaustive : ∀ x : A, ∃ d : ℤ, x ∈ F d)
    (hseparated : ∀ x : A, (∀ d : ℤ, x ∈ F d) → x = 0)
    {x : A} (hx : x ≠ 0) :
    x ∈ F (degree F x) ∧ ∀ e : ℤ, x ∈ F e → degree F x ≤ e := by
  obtain ⟨d, hd, hleast⟩ := exists_least_index F hmono hexhaustive hseparated hx
  rw [degree_eq_of_least F hd hleast]
  exact ⟨hd, hleast⟩

/-- Membership in a filtration layer is equivalent to the integer degree bound.
@isnad1 id=iff.4h4v.s6.21d3651c799c from=translated src=- shape=9e97d819 vocab=f5a2b85a
-/
theorem mem_iff_degree_le (F : ℤ → Set A) (hmono : Monotone F)
    (hexhaustive : ∀ x : A, ∃ d : ℤ, x ∈ F d)
    (hseparated : ∀ x : A, (∀ d : ℤ, x ∈ F d) → x = 0)
    {x : A} (hx : x ≠ 0) (e : ℤ) :
    x ∈ F e ↔ degree F x ≤ e := by
  obtain ⟨hd, hleast⟩ := degree_spec F hmono hexhaustive hseparated hx
  exact ⟨hleast e, fun he => hmono he hd⟩

/-- The preceding layer misses every nonzero element.
@isnad1 id=not.4h3v.s6.73847ac65620 from=translated src=- shape=14d05011 vocab=41b1dcec
-/
theorem not_mem_degree_sub_one (F : ℤ → Set A) (hmono : Monotone F)
    (hexhaustive : ∀ x : A, ∃ d : ℤ, x ∈ F d)
    (hseparated : ∀ x : A, (∀ d : ℤ, x ∈ F d) → x = 0)
    {x : A} (hx : x ≠ 0) : x ∉ F (degree F x - 1) := by
  intro h
  have := (degree_spec F hmono hexhaustive hseparated hx).2 _ h
  omega

/-- The degree is characterized by membership in a layer and failure of
membership in the immediately preceding layer.
@isnad1 id=iff.4h4v.s7.dd7ca19a7cc1 from=translated src=- shape=9436b3da vocab=41b1dcec
-/
theorem degree_eq_iff_initial (F : ℤ → Set A) (hmono : Monotone F)
    (hexhaustive : ∀ x : A, ∃ d : ℤ, x ∈ F d)
    (hseparated : ∀ x : A, (∀ d : ℤ, x ∈ F d) → x = 0)
    {x : A} (hx : x ≠ 0) (d : ℤ) :
    degree F x = d ↔ x ∈ F d ∧ x ∉ F (d - 1) := by
  constructor
  · rintro rfl
    exact ⟨(degree_spec F hmono hexhaustive hseparated hx).1,
      not_mem_degree_sub_one F hmono hexhaustive hseparated hx⟩
  · rintro ⟨hd, hprev⟩
    exact initial_index_unique F hmono
      (degree_spec F hmono hexhaustive hseparated hx).1
      (not_mem_degree_sub_one F hmono hexhaustive hseparated hx) hd hprev

/-- Being outside the zeroth layer is exactly positivity of filtration degree.
@isnad1 id=iff.4h3v.s6.d72b2731227f from=translated src=- shape=2a4f8f28 vocab=0d94f443
-/
theorem degree_pos_iff (F : ℤ → Set A) (hmono : Monotone F)
    (hexhaustive : ∀ x : A, ∃ d : ℤ, x ∈ F d)
    (hseparated : ∀ x : A, (∀ d : ℤ, x ∈ F d) → x = 0)
    {x : A} (hx : x ≠ 0) :
    0 < degree F x ↔ x ∉ F 0 := by
  rw [mem_iff_degree_le F hmono hexhaustive hseparated hx 0]
  exact lt_iff_not_ge

end LeastDegree

section InitialForm

variable {K A : Type*} [Ring K] [AddCommGroup A] [Module K A]

/-- A representative in the first possible layer is nonzero in the quotient by
its preceding layer.  This is the nonvanishing needed for an initial form.
@isnad1 id=ne.2h5v.s10.c7c8f1f5e61b from=translated src=- shape=83c187e4 vocab=78e56349
-/
theorem initial_form_ne_zero (F : ℤ → Submodule K A) {d : ℤ} {x : A}
    (hx : x ∈ F d) (hxprev : x ∉ F (d - 1)) :
    (Submodule.Quotient.mk ⟨x, hx⟩ :
      (F d) ⧸ (F (d - 1)).comap (F d).subtype) ≠ 0 := by
  intro h
  have hmem : (⟨x, hx⟩ : F d) ∈ (F (d - 1)).comap (F d).subtype :=
    (Submodule.Quotient.mk_eq_zero _).mp h
  exact hxprev hmem

/-- Separation phrased as a lattice intersection implies elementwise separation.
@isnad1 id=eq.2h4v.s7.b8d99065c5e4 from=translated src=- shape=e2b28d83 vocab=a8c65aff
-/
theorem separated_of_iInf_eq_bot (F : ℤ → Submodule K A) (hF : ⨅ d, F d = ⊥)
    (x : A) (hx : ∀ d : ℤ, x ∈ F d) : x = 0 := by
  have hx' : x ∈ ⨅ d, F d := (Submodule.mem_iInf F).mpr hx
  rw [hF] at hx'
  exact hx'

/-- The source's exhaustive separated filtration has a nonzero initial form for
every nonzero element, as a genuine quotient-module element.
@isnad1 id=ex.4h4v.s10.480918d2293b from=translated src=- shape=1a21e25f vocab=d47042a1
-/
theorem exists_nonzero_initial_form (F : ℤ → Submodule K A) (hmono : Monotone F)
    (hexhaustive : ∀ x : A, ∃ d : ℤ, x ∈ F d) (hF : ⨅ d, F d = ⊥)
    {x : A} (hx : x ≠ 0) :
    ∃ (d : ℤ) (hd : x ∈ F d),
      (Submodule.Quotient.mk ⟨x, hd⟩ :
        (F d) ⧸ (F (d - 1)).comap (F d).subtype) ≠ 0 := by
  obtain ⟨d, hd, hprev⟩ := exists_initial_index
    (fun d => (F d : Set A)) (fun _ _ hij => hmono hij)
    hexhaustive (separated_of_iInf_eq_bot F hF) hx
  exact ⟨d, hd, initial_form_ne_zero F hd hprev⟩

end InitialForm

end IntegerFiltration
end StableCoordinate

end OAI
