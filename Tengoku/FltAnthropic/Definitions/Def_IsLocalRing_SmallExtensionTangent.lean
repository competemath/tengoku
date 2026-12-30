import Tengoku

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

set_option autoImplicit false

noncomputable section

open IsLocalRing

namespace IsLocalRing.SmallExtension

variable {T S : Type} [CommRing T] [CommRing S] (σ : T →+* S)

def fibreProd : Subring (T × T) :=
  RingHom.eqLocus (σ.comp (RingHom.fst T T)) (σ.comp (RingHom.snd T T))

theorem mem_fibreProd {x : T × T} : x ∈ fibreProd σ ↔ σ x.1 = σ x.2 := Iff.rfl

def fst : fibreProd σ →+* T := (RingHom.fst T T).comp (fibreProd σ).subtype

def snd : fibreProd σ →+* T := (RingHom.snd T T).comp (fibreProd σ).subtype

@[simp] theorem fst_apply (x : fibreProd σ) : fst σ x = (x : T × T).1 := rfl
@[simp] theorem snd_apply (x : fibreProd σ) : snd σ x = (x : T × T).2 := rfl

theorem apply_fst_eq_apply_snd (x : fibreProd σ) : σ (fst σ x) = σ (snd σ x) := x.2

def diag : T →+* fibreProd σ :=
  ((RingHom.id T).prod (RingHom.id T)).codRestrict (fibreProd σ) (fun _ => rfl)

@[simp] theorem coe_diag (a : T) : ((diag σ a : fibreProd σ) : T × T) = (a, a) := rfl

theorem fst_diag (a : T) : fst σ (diag σ a) = a := rfl
theorem snd_diag (a : T) : snd σ (diag σ a) = a := rfl

def pair (a b : T) (h : σ a = σ b) : fibreProd σ := ⟨(a, b), h⟩

@[simp] theorem fst_pair (a b : T) (h : σ a = σ b) : fst σ (pair σ a b h) = a := rfl
@[simp] theorem snd_pair (a b : T) (h : σ a = σ b) : snd σ (pair σ a b h) = b := rfl

theorem ext_iff {x y : fibreProd σ} : x = y ↔ fst σ x = fst σ y ∧ snd σ x = snd σ y := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; exact Subtype.ext (Prod.ext h1 h2)

instance algebra {A : Type} [CommRing A] [Algebra A T] : Algebra A (fibreProd σ) :=
  ((diag σ).comp (algebraMap A T)).toAlgebra

theorem algebraMap_eq {A : Type} [CommRing A] [Algebra A T] (a : A) :
    algebraMap A (fibreProd σ) a = diag σ (algebraMap A T a) := rfl

section Local

variable [IsLocalRing T]

def diagMax : Ideal (fibreProd σ) := Ideal.span (diag σ '' (maximalIdeal T : Set T))

abbrev Tangent : Type := fibreProd σ ⧸ diagMax σ

def mk : fibreProd σ →+* Tangent σ := Ideal.Quotient.mk _

theorem mk_surjective : Function.Surjective (mk σ) := Ideal.Quotient.mk_surjective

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

@[simp] theorem res_mk (x : fibreProd σ) : res σ (mk σ x) = residue T (fst σ x) := rfl

theorem res_surjective : Function.Surjective (res σ) := by
  intro c
  obtain ⟨a, rfl⟩ := residue_surjective c
  exact ⟨mk σ (diag σ a), rfl⟩

theorem res_algebraMap {A : Type} [CommRing A] [Algebra A T] (a : A) :
    res σ (algebraMap A (Tangent σ) a) = residue T (algebraMap A T a) := rfl

end Local

section LocalB

variable [IsLocalRing T]

end LocalB

section Theta

variable [IsLocalRing T]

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

theorem isArtinianRing_tangent [IsLocalRing T] [IsArtinianRing T] : IsArtinianRing (Tangent σ) := by
  haveI := isArtinianRing_fibreProd σ
  infer_instance

end Artinian

end IsLocalRing.SmallExtension

end
