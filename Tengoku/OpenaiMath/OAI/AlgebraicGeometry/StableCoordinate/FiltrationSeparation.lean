import Tengoku

namespace OAI

/-!
# Separation for the integer filtration

The variables are ordered `(p,s,u,F,J)`.  The integer weight is
`-exp(p) + exp(F) + exp(J)`.  This file proves the negative-weight
power-divisibility estimate, and separates every image filtration in a
Noetherian domain whenever the image of `p` is a nonunit.
-/

noncomputable section

namespace StableCoordinate
namespace Filtration

open MvPolynomial

/-- The source weight `(-1,0,0,1,1)` on exponent vectors.-/
def monomialWeight : (Fin 5 →₀ ℕ) →+ ℤ where
  toFun e := (e 3 : ℤ) + (e 4 : ℤ) - (e 0 : ℤ)
  map_zero' := by simp
  map_add' e f := by simp; omega

/--
@isnad1 id=eq.0h1v.s8.82e3f5bc0219 from=translated src=- shape=2ade8808 vocab=0fd43f61
-/
@[simp] theorem monomialWeight_apply (e : Fin 5 →₀ ℕ) :
    monomialWeight e = (e 3 : ℤ) + (e 4 : ℤ) - (e 0 : ℤ) := rfl

/-- A monomial of weight at most `-r` has at least `r` factors of `p`.
@isnad1 id=le.1h2v.s7.bf565d577db1 from=translated src=- shape=e59bd25d vocab=20150e07
-/
theorem exponent_zero_ge_of_weight_le_neg {e : Fin 5 →₀ ℕ} {r : ℕ}
    (h : monomialWeight e ≤ -(r : ℤ)) : r ≤ e 0 := by
  simp only [monomialWeight_apply] at h
  omega

variable (K : Type*) [CommRing K]

/-- The span of the monomials of integer source weight at most `d`.-/
def piece (d : ℤ) : Submodule K (MvPolynomial (Fin 5) K) :=
  Submodule.span K {q | ∃ e, monomialWeight e ≤ d ∧ q = monomial e 1}

/-- The source filtration is increasing.
@isnad1 id=monotone.0h1v.s7.383d9563469f from=translated src=- shape=4e80e6b1 vocab=f7243728
-/
theorem piece_mono : Monotone (piece K) := by
  intro d e hde
  apply Submodule.span_mono
  rintro q ⟨m, hm, rfl⟩
  exact ⟨m, hm.trans hde, rfl⟩

/-- Every negative-weight monomial is divisible by the corresponding power of `p`.
@isnad1 id=dvd.1h4v.s9.058866e998b8 from=translated src=- shape=1d6d947d vocab=1df6b30e
-/
theorem pow_X_zero_dvd_monomial {e : Fin 5 →₀ ℕ} {r : ℕ}
    (h : monomialWeight e ≤ -(r : ℤ)) (c : K) :
    (X (0 : Fin 5) : MvPolynomial (Fin 5) K) ^ r ∣ monomial e c := by
  rw [X_pow_eq_monomial, monomial_dvd_monomial]
  refine ⟨Or.inr ?_, one_dvd _⟩
  exact Finsupp.single_le_iff.mpr (exponent_zero_ge_of_weight_le_neg h)

/-- The negative source piece is contained in the principal ideal `(p^r)`.
@isnad1 id=le.0h2v.s9.74effc16c38d from=translated src=- shape=3e6d15f5 vocab=f49c8672
-/
theorem piece_neg_le_span_pow (r : ℕ) :
    piece K (-(r : ℤ)) ≤
      (Ideal.span {((X (0 : Fin 5) : MvPolynomial (Fin 5) K) ^ r)}).restrictScalars K := by
  apply Submodule.span_le.mpr
  rintro q ⟨e, he, rfl⟩
  exact Ideal.mem_span_singleton.mpr (pow_X_zero_dvd_monomial K he 1)

/-- A monomial belongs to its assigned filtration piece.
@isnad1 id=mem.1h4v.s9.69e6741c5ed4 from=translated src=- shape=df6648db vocab=d78f5633
-/
theorem monomial_mem_piece {e : Fin 5 →₀ ℕ} {d : ℤ}
    (h : monomialWeight e ≤ d) (c : K) : monomial e c ∈ piece K d := by
  have hm : monomial e (1 : K) ∈ piece K d :=
    Submodule.subset_span ⟨e, h, rfl⟩
  simpa only [smul_monomial, smul_eq_mul, mul_one] using (piece K d).smul_mem c hm

/-- Membership can equivalently be tested on the support.
@isnad1 id=iff.0h3v.s8.59d332cdc895 from=translated src=- shape=27e1383f vocab=42557e83
-/
theorem mem_piece_iff {q : MvPolynomial (Fin 5) K} {d : ℤ} :
    q ∈ piece K d ↔ ∀ e ∈ q.support, monomialWeight e ≤ d := by
  classical
  constructor
  · intro hq
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨e, he, rfl⟩ := hq
      intro m hm
      have hm' : m = e := Finset.mem_singleton.mp (support_monomial_subset hm)
      simpa [hm'] using he
    | zero => simp
    | add q r hq hr ihq ihr =>
      intro e he
      rcases Finset.mem_union.mp (support_add he) with he | he
      · exact ihq e he
      · exact ihr e he
    | smul c q hq ihq =>
      intro e he
      exact ihq e (support_smul he)
  · intro hq
    rw [q.as_sum]
    apply Submodule.sum_mem
    intro e he
    exact monomial_mem_piece K (hq e he) _

/-- Exhaustiveness of the filtration on the five-variable polynomial ring.
@isnad1 id=ex.0h2v.s7.3ba32024d24f from=translated src=- shape=c95e4899 vocab=6b64df8f
-/
theorem exists_mem_piece (q : MvPolynomial (Fin 5) K) :
    ∃ d : ℤ, q ∈ piece K d := by
  classical
  refine ⟨(q.support.sup fun e => (monomialWeight e).toNat : ℕ), mem_piece_iff K |>.mpr ?_⟩
  intro e he
  have hsup : (monomialWeight e).toNat ≤ q.support.sup (fun e => (monomialWeight e).toNat) :=
    Finset.le_sup (f := fun e => (monomialWeight e).toNat) he
  omega

/-- The constant one has weight zero.
@isnad1 id=mem.0h1v.s7.355c56d76831 from=translated src=- shape=65fb9c33 vocab=6b64df8f
-/
theorem one_mem_piece : (1 : MvPolynomial (Fin 5) K) ∈ piece K 0 := by
  simpa only [monomial_zero', C_1] using
    (monomial_mem_piece K (e := 0) (d := 0) (by simp) 1)

/-- Multiplication adds filtration indices, including negative indices.
@isnad1 id=mem.2h5v.s9.516d5b0ee825 from=translated src=- shape=2ebc5189 vocab=a711c70d
-/
theorem mul_mem_piece {q r : MvPolynomial (Fin 5) K} {d e : ℤ}
    (hq : q ∈ piece K d) (hr : r ∈ piece K e) : q * r ∈ piece K (d + e) := by
  classical
  induction hq, hr using Submodule.span_induction₂ with
  | mem_mem q r hq hr =>
    obtain ⟨m, hm, rfl⟩ := hq
    obtain ⟨n, hn, rfl⟩ := hr
    rw [monomial_mul_monomial]
    apply monomial_mem_piece
    simpa only [map_add] using add_le_add hm hn
  | zero_left => simp
  | zero_right => simp
  | add_left q r s hq hr hs ihq ihr =>
    rw [add_mul]
    exact (piece K _).add_mem ihq ihr
  | add_right q r s hq hr hs ihr ihs =>
    rw [mul_add]
    exact (piece K _).add_mem ihr ihs
  | smul_left c q r hq hr ihr =>
    rw [smul_mul_assoc]
    exact (piece K _).smul_mem c ihr
  | smul_right c q r hq hr ihr =>
    rw [mul_smul_comm]
    exact (piece K _).smul_mem c ihr

variable {K}
variable {A : Type*} [CommRing A] [Algebra K A]

/-- The image filtration under a polynomial presentation.  In particular this
is the quotient filtration when `φ` is an ideal quotient homomorphism.-/
def imagePiece (φ : MvPolynomial (Fin 5) K →ₐ[K] A) (d : ℤ) : Submodule K A :=
  (piece K d).map φ.toLinearMap

/-- The image filtration is increasing.
@isnad1 id=monotone.0h3v.s7.82aa7305cf46 from=translated src=- shape=a87ceb93 vocab=64176104
-/
theorem imagePiece_mono (φ : MvPolynomial (Fin 5) K →ₐ[K] A) :
    Monotone (imagePiece φ) := by
  intro d e hde
  exact Submodule.map_mono (piece_mono K hde)

/-- A surjective polynomial presentation gives an exhaustive image filtration.
@isnad1 id=ex.1h4v.s8.3460ac8651ee from=translated src=- shape=a1e94c11 vocab=90795269
-/
theorem exists_mem_imagePiece (φ : MvPolynomial (Fin 5) K →ₐ[K] A)
    (hφ : Function.Surjective φ) (a : A) : ∃ d : ℤ, a ∈ imagePiece φ d := by
  obtain ⟨q, rfl⟩ := hφ a
  obtain ⟨d, hd⟩ := exists_mem_piece K q
  exact ⟨d, q, hd, rfl⟩

/-- A source generator belongs to the piece specified by its weight.
@isnad1 id=mem.0h2v.s8.026ba48f368a from=translated src=- shape=675367bf vocab=b5741466
-/
theorem X_mem_piece (i : Fin 5) :
    (X i : MvPolynomial (Fin 5) K) ∈ piece K (monomialWeight (Finsupp.single i 1)) := by
  exact monomial_mem_piece K le_rfl 1

/-- The negative degree of the distinguished variable is available before
separation or identification of the associated graded ring.
@isnad1 id=mem.0h1v.s7.1a74b23db08d from=translated src=- shape=f9cb5155 vocab=5d52fe75
-/
theorem X_zero_mem_piece_neg_one :
    (X (0 : Fin 5) : MvPolynomial (Fin 5) K) ∈ piece K (-1) := by
  simpa [monomialWeight] using (X_mem_piece (K := K) 0)

/-- The image of the distinguished variable belongs to degree `-1`.
@isnad1 id=mem.0h3v.s8.ab7f6cd98870 from=translated src=- shape=3b49543d vocab=5516c330
-/
theorem image_X_zero_mem_neg_one (φ : MvPolynomial (Fin 5) K →ₐ[K] A) :
    φ (X 0) ∈ imagePiece φ (-1) :=
  ⟨X 0, X_zero_mem_piece_neg_one, rfl⟩

/-- The image filtration is multiplicative.
@isnad1 id=mem.2h7v.s8.fd3493c741a0 from=translated src=- shape=ec74c2dd vocab=bdd0ce3b
-/
theorem mul_mem_imagePiece (φ : MvPolynomial (Fin 5) K →ₐ[K] A)
    {a b : A} {d e : ℤ} (ha : a ∈ imagePiece φ d) (hb : b ∈ imagePiece φ e) :
    a * b ∈ imagePiece φ (d + e) := by
  obtain ⟨q, hq, rfl⟩ := ha
  obtain ⟨r, hr, rfl⟩ := hb
  exact ⟨q * r, mul_mem_piece K hq hr, map_mul φ q r⟩

instance (φ : MvPolynomial (Fin 5) K →ₐ[K] A) : SetLike.GradedMonoid (imagePiece φ) where
  one_mem := ⟨1, one_mem_piece K, map_one φ⟩
  mul_mem := fun _ _ _ _ ha hb => mul_mem_imagePiece φ ha hb

/-- Divisibility survives the polynomial presentation.
@isnad1 id=dvd.1h5v.s8.dcb14c897e41 from=translated src=- shape=3f8e9d0c vocab=f29c173e
-/
theorem pow_dvd_of_mem_imagePiece_neg (φ : MvPolynomial (Fin 5) K →ₐ[K] A)
    {r : ℕ} {a : A} (ha : a ∈ imagePiece φ (-(r : ℤ))) :
    φ (X 0) ^ r ∣ a := by
  obtain ⟨q, hq, rfl⟩ := ha
  have hdiv : (X (0 : Fin 5) : MvPolynomial (Fin 5) K) ^ r ∣ q :=
    Ideal.mem_span_singleton.mp (piece_neg_le_span_pow K r hq)
  simpa only [map_pow, AlgHom.toLinearMap_apply] using map_dvd φ hdiv

/-- Krull intersection separates the image filtration.  No claim that every
image has this property is made: the noetherian-domain and nonunit hypotheses
are explicit and must be supplied by a polynomial-presentation theorem.-/
theorem eq_zero_of_mem_all_imagePieces [IsNoetherianRing A] [IsDomain A]
    (φ : MvPolynomial (Fin 5) K →ₐ[K] A) (hp : ¬ IsUnit (φ (X 0)))
    {a : A} (ha : ∀ d : ℤ, a ∈ imagePiece φ d) : a = 0 := by
  let I : Ideal A := Ideal.span {φ (X 0)}
  have hI : I ≠ ⊤ := by
    simpa only [I, ne_eq, Ideal.span_singleton_eq_top] using hp
  have hmem : a ∈ ⨅ r : ℕ, I ^ r := by
    apply Ideal.mem_iInf.mpr
    intro r
    change a ∈ (Ideal.span {φ (X 0)}) ^ r
    rw [Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton.mpr (pow_dvd_of_mem_imagePiece_neg φ (ha (-(r : ℤ))))
  rw [Ideal.iInf_pow_eq_bot_of_isDomain I hI] at hmem
  exact hmem

/-- Equivalent submodule-valued statement of separation.
@isnad1 id=eq.1h3v.s8.398783811d71 from=translated src=- shape=5bd0e79a vocab=1d8049fe
-/
theorem iInf_imagePiece_eq_bot [IsNoetherianRing A] [IsDomain A]
    (φ : MvPolynomial (Fin 5) K →ₐ[K] A) (hp : ¬ IsUnit (φ (X 0))) :
    (⨅ d : ℤ, imagePiece φ d) = ⊥ := by
  apply eq_bot_iff.mpr
  intro a ha
  exact eq_zero_of_mem_all_imagePieces φ hp ((Submodule.mem_iInf _).mp ha)

end Filtration
end StableCoordinate

end

end OAI
