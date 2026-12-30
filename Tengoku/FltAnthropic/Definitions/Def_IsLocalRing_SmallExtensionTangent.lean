import Tengoku

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

set_option autoImplicit false

noncomputable section

open IsLocalRing

namespace IsLocalRing.SmallExtension

variable {T S : Type} [CommRing T] [CommRing S] (σ : T →+* S)

def fibreProd : Subring (T × T) :=
  RingHom.eqLocus (σ.comp (RingHom.fst T T)) (σ.comp (RingHom.snd T T))

/--
@isnad1 id=iff.0h4v.s7.d214e18fd4d2 from=translated src=- shape=10e44c90 vocab=c5eba6d5
-/
theorem mem_fibreProd {x : T × T} : x ∈ fibreProd σ ↔ σ x.1 = σ x.2 := Iff.rfl

def fst : fibreProd σ →+* T := (RingHom.fst T T).comp (fibreProd σ).subtype

def snd : fibreProd σ →+* T := (RingHom.snd T T).comp (fibreProd σ).subtype

/--
@isnad1 id=eq.0h4v.s9.a553a842de45 from=translated src=- shape=b7781cf7 vocab=62c79b7f
-/
@[simp] theorem fst_apply (x : fibreProd σ) : fst σ x = (x : T × T).1 := rfl
/--
@isnad1 id=eq.0h4v.s9.68f7092b1eaa from=translated src=- shape=b7781cf7 vocab=b8897e1c
-/
@[simp] theorem snd_apply (x : fibreProd σ) : snd σ x = (x : T × T).2 := rfl

/--
@isnad1 id=eq.0h4v.s10.cd06c2e25352 from=translated src=- shape=fb901736 vocab=145f6141
-/
theorem apply_fst_eq_apply_snd (x : fibreProd σ) : σ (fst σ x) = σ (snd σ x) := x.2

def diag : T →+* fibreProd σ :=
  ((RingHom.id T).prod (RingHom.id T)).codRestrict (fibreProd σ) (fun _ => rfl)

/--
@isnad1 id=eq.0h4v.s9.ae7652d3602c from=translated src=- shape=411f2952 vocab=062de40c
-/
@[simp] theorem coe_diag (a : T) : ((diag σ a : fibreProd σ) : T × T) = (a, a) := rfl

/--
@isnad1 id=eq.0h4v.s10.419f85649a69 from=translated src=- shape=6c67ce27 vocab=25eb1e84
-/
theorem fst_diag (a : T) : fst σ (diag σ a) = a := rfl
/--
@isnad1 id=eq.0h4v.s10.1f1d1a10e46e from=translated src=- shape=6c67ce27 vocab=4015e6d2
-/
theorem snd_diag (a : T) : snd σ (diag σ a) = a := rfl

def pair (a b : T) (h : σ a = σ b) : fibreProd σ := ⟨(a, b), h⟩

/--
@isnad1 id=eq.1h5v.s9.eaddcdb0e636 from=translated src=- shape=c55b9ec1 vocab=3daa7c98
-/
@[simp] theorem fst_pair (a b : T) (h : σ a = σ b) : fst σ (pair σ a b h) = a := rfl
/--
@isnad1 id=eq.1h5v.s9.06a940cddcc8 from=translated src=- shape=393ea4fd vocab=135d3499
-/
@[simp] theorem snd_pair (a b : T) (h : σ a = σ b) : snd σ (pair σ a b h) = b := rfl

/--
@isnad1 id=iff.0h5v.s11.1a853aafe467 from=translated src=- shape=2fbc1e0b vocab=145f6141
-/
theorem ext_iff {x y : fibreProd σ} : x = y ↔ fst σ x = fst σ y ∧ snd σ x = snd σ y := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; exact Subtype.ext (Prod.ext h1 h2)

instance algebra {A : Type} [CommRing A] [Algebra A T] : Algebra A (fibreProd σ) :=
  ((diag σ).comp (algebraMap A T)).toAlgebra

/--
@isnad1 id=eq.0h5v.s10.78b57d864417 from=translated src=- shape=6590318c vocab=bd34bead
-/
theorem algebraMap_eq {A : Type} [CommRing A] [Algebra A T] (a : A) :
    algebraMap A (fibreProd σ) a = diag σ (algebraMap A T a) := rfl

section Local

variable [IsLocalRing T]

def diagMax : Ideal (fibreProd σ) := Ideal.span (diag σ '' (maximalIdeal T : Set T))

abbrev Tangent : Type := fibreProd σ ⧸ diagMax σ

def mk : fibreProd σ →+* Tangent σ := Ideal.Quotient.mk _

/--
@isnad1 id=surjecti.0h3v.s10.4c1bde0e858a from=translated src=- shape=fd55057b vocab=222a7389
-/
theorem mk_surjective : Function.Surjective (mk σ) := Ideal.Quotient.mk_surjective

/--
@isnad1 id=eq.0h5v.s11.1bee130f89c5 from=translated src=- shape=e16b30c3 vocab=0ec71bf0
-/
theorem algebraMap_tangent {A : Type} [CommRing A] [Algebra A T] (a : A) :
    algebraMap A (Tangent σ) a = mk σ (diag σ (algebraMap A T a)) := rfl

def res : Tangent σ →+* ResidueField T :=
  Ideal.Quotient.lift (diagMax σ) ((residue T).comp (fst σ)) (fun x hx => by
    rw [RingHom.comp_apply, residue_eq_zero_iff]
    have hx' : x ∈ Ideal.span (diag σ '' (maximalIdeal T : Set T)) := hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx'
    · rintro y ⟨m, hm, rfl⟩; exact hm
    · simp
    · rintro y z - - hy hz; rw [map_add]; exact Ideal.add_mem _ hy hz
    · rintro c y - hy; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hy)

/--
@isnad1 id=eq.0h4v.s11.0b38b624112f from=translated src=- shape=378dff08 vocab=239f0d80
-/
@[simp] theorem res_mk (x : fibreProd σ) : res σ (mk σ x) = residue T (fst σ x) := rfl

/--
@isnad1 id=surjecti.0h3v.s8.9fdde0c15114 from=translated src=- shape=82076d40 vocab=2a87014b
-/
theorem res_surjective : Function.Surjective (res σ) := by
  intro c
  obtain ⟨a, rfl⟩ := residue_surjective c
  exact ⟨mk σ (diag σ a), rfl⟩

/--
@isnad1 id=eq.0h5v.s9.9b1885df3ea2 from=translated src=- shape=05dc30fa vocab=2f5e56eb
-/
theorem res_algebraMap {A : Type} [CommRing A] [Algebra A T] (a : A) :
    res σ (algebraMap A (Tangent σ) a) = residue T (algebraMap A T a) := rfl

end Local

section LocalB

variable [IsLocalRing T]

end LocalB

section Theta

variable [IsLocalRing T]

/--
@isnad1 id=eq.0h4v.s10.d7d5766e74c4 from=translated src=- shape=0abfb3d6 vocab=b438b9ac
-/
theorem natCast_tangent_eq (n : ℕ) : (n : Tangent σ) = mk σ (diag σ n) := by
  rw [map_natCast, map_natCast]

end Theta

section Artinian

def fibreProdSubmodule : Submodule T (T × T) where
  carrier := fibreProd σ
  zero_mem' := (fibreProd σ).zero_mem
  add_mem' := fun ha hb => (fibreProd σ).add_mem ha hb
  smul_mem' := fun c x hx => by
    show σ (c • x).1 = σ (c • x).2
    rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, map_mul, map_mul, show σ x.1 = σ x.2 from hx]

/--
@isnad1 id=isartini.0h3v.s7.ee794a8da1b0 from=translated src=- shape=88901dd6 vocab=b4a1bb4d
-/
theorem isArtinianRing_fibreProd [IsArtinianRing T] : IsArtinianRing (fibreProd σ) := by
  haveI : IsNoetherianRing T := inferInstance
  haveI : Module.Finite T (fibreProdSubmodule σ) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  let e : fibreProdSubmodule σ ≃ₗ[T] fibreProd σ :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  haveI : Module.Finite T (fibreProd σ) := Module.Finite.equiv e
  exact IsArtinianRing.of_finite T (fibreProd σ)

/--
@isnad1 id=isartini.0h3v.s7.d1ee8bba5afa from=translated src=- shape=440d384a vocab=fa9bbc67
-/
theorem isArtinianRing_tangent [IsLocalRing T] [IsArtinianRing T] : IsArtinianRing (Tangent σ) := by
  haveI := isArtinianRing_fibreProd σ
  infer_instance

end Artinian

end IsLocalRing.SmallExtension

end
