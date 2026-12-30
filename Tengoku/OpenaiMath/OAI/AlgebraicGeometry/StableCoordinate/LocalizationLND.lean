import Tengoku

namespace OAI

/-!
# Localization of locally nilpotent derivations at invariants

This module proves the localization step used twice in the manuscript:
Section 3 after equation (gr:iterate), and Section 5 before the univariate
locally nilpotent derivation argument.  Denominators are required to be
annihilated by the derivation; there is no characteristic or domain assumption
for the extension and its local nilpotence.
-/

noncomputable section

namespace StableCoordinate
namespace LocalizationLND

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable (D : Derivation k A A) (M : Submonoid A)
variable (hM : ∀ m : M, D (m : A) = 0)

include hM

private theorem numerator_wellDefined {a c : A} {b d : M}
    (h : Localization.r M (a, b) (c, d)) :
    Localization.mk (D a) b = Localization.mk (D c) d := by
  apply Localization.mk_eq_mk_iff.mpr
  obtain ⟨e, he⟩ := Localization.r_iff_exists.mp h
  apply Localization.r_iff_exists.mpr
  refine ⟨e, ?_⟩
  have hd := congrArg D he
  simpa only [Derivation.leibniz, hM, smul_eq_mul, mul_zero, zero_mul,
    add_zero, zero_add] using hd

/-- On fractions with invariant denominators the extension differentiates only
the numerator.-/
def localizeFun (x : Localization M) : Localization M :=
  Localization.liftOn x (fun a b => Localization.mk (D a) b)
    (numerator_wellDefined D M hM)

/--
@isnad1 id=eq.1h6v.s8.66788a178bb0 from=translated src=- shape=69e036e5 vocab=18ae9104
-/
@[simp] theorem localizeFun_mk (a : A) (b : M) :
    localizeFun D M hM (Localization.mk a b) = Localization.mk (D a) b := rfl

private theorem localizeFun_add (x y : Localization M) :
    localizeFun D M hM (x + y) = localizeFun D M hM x + localizeFun D M hM y := by
  induction x using Localization.induction_on with | H x =>
  induction y using Localization.induction_on with | H y =>
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  simp only [Localization.add_mk, localizeFun_mk, map_add,
    Derivation.leibniz, hM, smul_eq_mul, mul_zero, add_zero]

private theorem localizeFun_one : localizeFun D M hM 1 = 0 := by
  rw [← Localization.mk_one, localizeFun_mk, D.map_one_eq_zero, Localization.mk_zero]

private theorem localizeFun_mul (x y : Localization M) :
    localizeFun D M hM (x * y) =
      x * localizeFun D M hM y + y * localizeFun D M hM x := by
  induction x using Localization.induction_on with | H x =>
  induction y using Localization.induction_on with | H y =>
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  simp only [Localization.mk_mul, localizeFun_mk, Derivation.leibniz, smul_eq_mul]
  rw [mul_comm d b, Localization.add_mk_self]

private theorem localizeFun_algebraMap (r : k) :
    localizeFun D M hM (algebraMap k (Localization M) r) = 0 := by
  rw [← Localization.mk_algebraMap, localizeFun_mk, D.map_algebraMap, Localization.mk_zero]

/-- Extend a derivation to a localization whose denominators it annihilates.-/
def localize : Derivation k (Localization M) (Localization M) where
  toFun := localizeFun D M hM
  map_add' := localizeFun_add D M hM
  map_smul' r x := by
    simp only [Algebra.smul_def, RingHom.id_apply, localizeFun_mul,
      localizeFun_algebraMap, mul_zero, add_zero]
  map_one_eq_zero' := localizeFun_one D M hM
  leibniz' x y := by
    change localizeFun D M hM (x * y) =
      x * localizeFun D M hM y + y * localizeFun D M hM x
    exact localizeFun_mul D M hM x y

/--
@isnad1 id=eq.1h6v.s9.03e2c6305d4a from=translated src=- shape=2203b444 vocab=6de1b128
-/
@[simp] theorem localize_mk (a : A) (b : M) :
    localize D M hM (Localization.mk a b) = Localization.mk (D a) b := rfl

/--
@isnad1 id=eq.1h5v.s9.fa5b6e5f0e9b from=translated src=- shape=bcfbf290 vocab=c9814646
-/
@[simp] theorem localize_algebraMap (a : A) :
    localize D M hM (algebraMap A (Localization M) a) =
      algebraMap A (Localization M) (D a) := rfl

/-- Iteration continues to differentiate only the numerator.
@isnad1 id=eq.1h7v.s9.b73340d4db29 from=translated src=- shape=532bf763 vocab=dbb284d6
-/
theorem localize_iterate_mk (n : ℕ) (a : A) (b : M) :
    (localize D M hM : Localization M → Localization M)^[n] (Localization.mk a b) =
      Localization.mk ((D : A → A)^[n] a) b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, localize_mk, Function.iterate_succ_apply']

/-- Local nilpotence is preserved on localization at invariant denominators.
@isnad1 id=ex.2h5v.s9.f1cfe4c8ad26 from=translated src=- shape=8f1af4c2 vocab=c3062faf
-/
theorem localize_locallyNilpotent
    (hD : ∀ a : A, ∃ n : ℕ, (D : A → A)^[n] a = 0) :
    ∀ x : Localization M, ∃ n : ℕ,
      (localize D M hM : Localization M → Localization M)^[n] x = 0 := by
  intro x
  induction x using Localization.induction_on with | H x =>
  rcases x with ⟨a, b⟩
  obtain ⟨n, hn⟩ := hD a
  refine ⟨n, ?_⟩
  rw [localize_iterate_mk, hn, Localization.mk_zero]

omit hM

section Transport

variable {B : Type*} [CommRing B] [Algebra k B]

/-- Transport a derivation across an algebra equivalence.-/
def transport (e : A ≃ₐ[k] B) : Derivation k B B :=
  D.liftOfRightInverse e.apply_symm_apply (fun a ha => by
    have ha' : a = 0 := e.injective (ha.trans (map_zero e).symm)
    simp [ha'])

/--
@isnad1 id=eq.0h6v.s9.6bd48774a23c from=translated src=- shape=fc486a89 vocab=706b24c6
-/
@[simp] theorem transport_apply (e : A ≃ₐ[k] B) (a : A) :
    transport D e (e a) = e (D a) :=
  Derivation.liftOfRightInverse_apply _ _ a

/-- Iteration commutes with transport.
@isnad1 id=eq.0h7v.s9.ff34c65aca53 from=translated src=- shape=da7d9b2f vocab=ec011fe1
-/
theorem transport_iterate (e : A ≃ₐ[k] B) (n : ℕ) (a : A) :
    (transport D e : B → B)^[n] (e a) = e ((D : A → A)^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, transport_apply, Function.iterate_succ_apply']

/-- Local nilpotence is independent of the chosen algebra presentation.
@isnad1 id=ex.1h6v.s8.47475a6cd184 from=translated src=- shape=68e1d7e1 vocab=ec011fe1
-/
theorem transport_locallyNilpotent (e : A ≃ₐ[k] B)
    (hD : ∀ a : A, ∃ n : ℕ, (D : A → A)^[n] a = 0) :
    ∀ b : B, ∃ n : ℕ, (transport D e : B → B)^[n] b = 0 := by
  intro b
  obtain ⟨a, rfl⟩ := e.surjective b
  obtain ⟨n, hn⟩ := hD a
  exact ⟨n, by rw [transport_iterate, hn, map_zero]⟩

end Transport

section AnyLocalization
include hM

variable (S : Type*) [CommRing S] [Algebra A S] [IsLocalization M S]
  [Algebra k S] [IsScalarTower k A S]

/-- Extend to any algebra satisfying the localization universal property.-/
def localizeTo : Derivation k S S :=
  transport (localize D M hM) ((Localization.algEquiv M S).restrictScalars k)

/--
@isnad1 id=eq.1h7v.s9.30bd0d694fed from=translated src=- shape=63feca31 vocab=243f81b9
-/
@[simp] theorem localizeTo_mk' (a : A) (b : M) :
    localizeTo D M hM S (IsLocalization.mk' S a b) = IsLocalization.mk' S (D a) b := by
  change transport (localize D M hM) ((Localization.algEquiv M S).restrictScalars k)
    (IsLocalization.mk' S a b) = _
  rw [← Localization.algEquiv_mk, ← AlgEquiv.restrictScalars_apply k, transport_apply]
  change Localization.algEquiv M S (localize D M hM (Localization.mk a b)) = _
  rw [localize_mk, Localization.algEquiv_mk]

/--
@isnad1 id=eq.1h6v.s9.cf4d2fbf7c1b from=translated src=- shape=ad4640b1 vocab=8372737c
-/
@[simp] theorem localizeTo_algebraMap (a : A) :
    localizeTo D M hM S (algebraMap A S a) = algebraMap A S (D a) := by
  rw [← IsLocalization.mk'_one (S := S) (M := M) a, localizeTo_mk',
    IsLocalization.mk'_one]

/-- The extension to any localization is locally nilpotent.
@isnad1 id=ex.2h6v.s9.7071cfca8abf from=translated src=- shape=0ffaa060 vocab=88358770
-/
theorem localizeTo_locallyNilpotent
    (hD : ∀ a : A, ∃ n : ℕ, (D : A → A)^[n] a = 0) :
    ∀ s : S, ∃ n : ℕ, (localizeTo D M hM S : S → S)^[n] s = 0 :=
  transport_locallyNilpotent _ _ (localize_locallyNilpotent D M hM hD)

/-- If localization is injective, a nonzero derivation remains nonzero.
@isnad1 id=ne.3h5v.s9.e76b9100eaec from=translated src=- shape=88e41ee8 vocab=601ec7c2
-/
theorem localizeTo_ne_zero (hinj : Function.Injective (algebraMap A S)) (hD : D ≠ 0) :
    localizeTo D M hM S ≠ 0 := by
  intro h
  apply hD
  ext a
  apply hinj
  have he := congrArg (fun (d : Derivation k S S) => d (algebraMap A S a)) h
  simpa only [localizeTo_algebraMap, zero_apply, map_zero] using he

end AnyLocalization

omit hM

section Away

variable (a : A) (ha : D a = 0)

include ha in
/-- Killing one element implies killing all powers used as denominators.
@isnad1 id=eq.1h5v.s8.627738fcfe72 from=translated src=- shape=d2655ca5 vocab=74c73163
-/
theorem annihilates_powers : ∀ m : Submonoid.powers a, D (m : A) = 0 := by
  rintro ⟨m, hm⟩
  obtain ⟨n, rfl⟩ := hm
  simp only [Derivation.leibniz_pow, ha, smul_zero]

variable (S : Type*) [CommRing S] [Algebra A S]
  [IsLocalization.Away a S] [Algebra k S] [IsScalarTower k A S]

/-- The common special case of localization at one invariant element.-/
def localizeAway : Derivation k S S :=
  localizeTo D (Submonoid.powers a) (annihilates_powers D a ha) S

/--
@isnad1 id=eq.1h6v.s9.c9c3bcf07586 from=translated src=- shape=6b23e093 vocab=62bcfb33
-/
@[simp] theorem localizeAway_algebraMap (b : A) :
    localizeAway D a ha S (algebraMap A S b) = algebraMap A S (D b) :=
  localizeTo_algebraMap D (Submonoid.powers a) (annihilates_powers D a ha) S b

/-- Localization at a single invariant preserves local nilpotence.
@isnad1 id=ex.2h6v.s8.30174d7192f4 from=translated src=- shape=26d2ea4a vocab=f20079e9
-/
theorem localizeAway_locallyNilpotent
    (hD : ∀ b : A, ∃ n : ℕ, (D : A → A)^[n] b = 0) :
    ∀ s : S, ∃ n : ℕ, (localizeAway D a ha S : S → S)^[n] s = 0 :=
  localizeTo_locallyNilpotent D (Submonoid.powers a) (annihilates_powers D a ha) S hD

end Away

end LocalizationLND
end StableCoordinate

end

end OAI
