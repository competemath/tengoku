import Tengoku

namespace OAI

/-!
# Highest components for integer-weighted polynomials

The weights may be negative. These lemmas give the top-product identity needed
in §3 for the initial ideal of a principal hypersurface relation.
-/

namespace StableCoordinate
namespace WeightedInitial

open MvPolynomial

variable {σ K : Type*} [CommSemiring K]

/-- Every monomial appearing in `p` has integer weight at most `d`.-/
def Bounded (w : σ → ℤ) (p : MvPolynomial σ K) (d : ℤ) : Prop :=
  ∀ m : σ →₀ ℕ, p.coeff m ≠ 0 → Finsupp.weight w m ≤ d

/--
@isnad1 id=bounded.0h4v.s5.12c5f8e5d726 from=translated src=- shape=f53f0366 vocab=440a8551
-/
lemma bounded_zero (w : σ → ℤ) (d : ℤ) : Bounded w (0 : MvPolynomial σ K) d := by
  intro m hm
  simp at hm

/--
@isnad1 id=bounded.2h6v.s5.94ad68f6437f from=translated src=- shape=8133566d vocab=813a7b9f
-/
lemma Bounded.mono {w : σ → ℤ} {p : MvPolynomial σ K} {d e : ℤ}
    (hp : Bounded w p d) (hde : d ≤ e) : Bounded w p e :=
  fun m hm => (hp m hm).trans hde

/--
@isnad1 id=bounded.2h6v.s6.9d0d2107b843 from=translated src=- shape=b603a07d vocab=f28d8133
-/
lemma Bounded.add {w : σ → ℤ} {p q : MvPolynomial σ K} {d : ℤ}
    (hp : Bounded w p d) (hq : Bounded w q d) : Bounded w (p + q) d := by
  intro m hm
  rw [AddMonoidAlgebra.coeff_add] at hm
  by_cases hpm : p.coeff m = 0
  · exact hq m (by simpa [hpm] using hm)
  · exact hp m hpm

/-- Coefficientwise boundedness is exactly the upper bound on weighted total degree.
@isnad1 id=iff.0h5v.s5.0bbead7b09e4 from=translated src=- shape=adcbad43 vocab=96beb21c
-/
theorem bounded_iff_degree_le {w : σ → ℤ} {p : MvPolynomial σ K} {d : ℤ} :
    Bounded w p d ↔ weightedTotalDegree' w p ≤ (d : WithBot ℤ) := by
  simp only [Bounded, weightedTotalDegree', Finset.sup_le_iff, mem_support_iff,
    WithBot.coe_le_coe]

/-- A monomial has the expected weight bound, with arbitrary coefficient.
@isnad1 id=bounded.1h6v.s8.78171c30146b from=translated src=- shape=2039e889 vocab=83dc53e1
-/
lemma bounded_monomial (w : σ → ℤ) (m : σ →₀ ℕ) (c : K) {d : ℤ}
    (hm : Finsupp.weight w m ≤ d) : Bounded w (monomial m c) d := by
  intro a ha
  have hw := isWeightedHomogeneous_monomial w m c rfl ha
  exact hw.le.trans hm

/-- A component strictly above a bound vanishes.
@isnad1 id=eq.2h6v.s8.942f12f8540d from=translated src=- shape=676f5d72 vocab=ef598cf9
-/
lemma component_eq_zero_of_bounded {w : σ → ℤ} {p : MvPolynomial σ K} {d e : ℤ}
    (hp : Bounded w p d) (hde : d < e) : weightedHomogeneousComponent w e p = 0 := by
  classical
  ext m
  rw [coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with hm
  · by_contra hc
    have := hp m hc
    omega
  · rfl

/-- Every nonzero polynomial has a highest integer-weight component.
@isnad1 id=ex.1h4v.s8.f5a9e073b71b from=translated src=- shape=d4425e31 vocab=34e8ab4a
-/
theorem exists_top {w : σ → ℤ} {p : MvPolynomial σ K} (hp : p ≠ 0) :
    ∃ d : ℤ, Bounded w p d ∧ weightedHomogeneousComponent w d p ≠ 0 := by
  classical
  have hs : p.support.Nonempty := support_nonempty.mpr hp
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image p.support (Finsupp.weight w) hs
  refine ⟨Finsupp.weight w m, ?_, ?_⟩
  · intro a ha
    exact hmax a (mem_support_iff.mpr ha)
  · intro h
    have heq := congrArg (fun q : MvPolynomial σ K => q.coeff m) h
    simp only [coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero] at heq
    exact (mem_support_iff.mp hm) heq

/-- A bound with a nonzero component is exactly the weighted total degree.
@isnad1 id=eq.2h5v.s8.b2efc204ecd3 from=translated src=- shape=21448c83 vocab=313046fa
-/
theorem degree_eq_of_top {w : σ → ℤ} {p : MvPolynomial σ K} {d : ℤ}
    (hb : Bounded w p d) (ht : weightedHomogeneousComponent w d p ≠ 0) :
    weightedTotalDegree' w p = (d : WithBot ℤ) := by
  apply le_antisymm
  · rw [weightedTotalDegree', Finset.sup_le_iff]
    intro m hm
    exact WithBot.coe_le_coe.mpr (hb m (mem_support_iff.mp hm))
  · obtain ⟨m, hm⟩ := exists_coeff_ne_zero ht
    rw [coeff_weightedHomogeneousComponent] at hm
    split_ifs at hm with hmd
    · have hb' := Finset.le_sup (f := fun a => (Finsupp.weight w a : WithBot ℤ))
        (mem_support_iff.mpr hm)
      simpa only [weightedTotalDegree', hmd] using hb'
    · exact (hm rfl).elim

section Domain
variable [NoZeroDivisors K]

end Domain

section Ring
variable {A : Type*} [CommRing A]

end Ring

end WeightedInitial
end StableCoordinate

end OAI
