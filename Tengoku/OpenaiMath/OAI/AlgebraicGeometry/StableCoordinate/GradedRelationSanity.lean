import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.ObstructionDefinitions
import Tengoku

namespace OAI

/-!
# Elementary certificates for the graded hypersurface

The negative-coordinate proof uses localization away from `p`.  This file
establishes that `p` is regular in the actual graded hypersurface quotient,
using the exact relation rather than a domain assumption.  It also supplies
localization-domain descent and nonvanishing certificates for the five
specified homogeneous generators.
-/

noncomputable section

namespace StableCoordinate.GradedRelationSanity

open MvPolynomial

section General

variable {R : Type*} [CommRing R] [DecompositionMonoid R]

/-- A coefficient relatively prime to a principal relation stays regular modulo it.
@isnad1 id=mem.1h3v.s9.f77d64e396fc from=translated src=- shape=ca98f14c vocab=27b802aa
-/
theorem quotient_mem_nonZeroDivisors {h p : R} (hr : IsRelPrime h p) :
    Ideal.Quotient.mk (Ideal.span ({h} : Set R)) p ∈
      nonZeroDivisors (R ⧸ Ideal.span ({h} : Set R)) := by
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact hr.dvd_of_dvd_mul_left hx

/-- Localization away from such a regular element is injective.
@isnad1 id=injectiv.1h4v.s9.3ceaca922163 from=translated src=- shape=466c9a18 vocab=1c111d4b
-/
theorem quotient_away_injective {h p : R} (hr : IsRelPrime h p)
    (S : Type*) [CommRing S] [Algebra (R ⧸ Ideal.span ({h} : Set R)) S]
    [IsLocalization.Away (Ideal.Quotient.mk (Ideal.span ({h} : Set R)) p) S] :
    Function.Injective (algebraMap (R ⧸ Ideal.span ({h} : Set R)) S) := by
  apply IsLocalization.injective (M := Submonoid.powers
    (Ideal.Quotient.mk (Ideal.span ({h} : Set R)) p)) S
  rintro _ ⟨n, rfl⟩
  exact pow_mem (quotient_mem_nonZeroDivisors hr) n

/-- Domain-ness descends from the localization, without assuming the quotient a domain.
@isnad1 id=isdomain.1h4v.s8.d93fbfb70599 from=translated src=- shape=6e02d5d8 vocab=58844c89
-/
theorem quotient_isDomain_of_away_isDomain {h p : R} (hr : IsRelPrime h p)
    (S : Type*) [CommRing S] [Algebra (R ⧸ Ideal.span ({h} : Set R)) S]
    [IsLocalization.Away (Ideal.Quotient.mk (Ideal.span ({h} : Set R)) p) S]
    [IsDomain S] : IsDomain (R ⧸ Ideal.span ({h} : Set R)) :=
  Function.Injective.isDomain (algebraMap (R ⧸ Ideal.span ({h} : Set R)) S)
    (quotient_away_injective hr S)

end General

section Actual

open StableCoordinate.Obstruction

variable (k : Type*) [Field k]

/-- `p` does not divide the displayed highest relation: specialize to (0,0,0,0,1).
@isnad1 id=not.0h1v.s7.c8d88aee1254 from=translated src=- shape=a35fefe1 vocab=34d07bbb
-/
theorem p_not_dvd_Hstar : ¬ (X 0 : P k 5) ∣ Hstar k := by
  rintro ⟨q, hq⟩
  have h := congrArg (eval (![0, 0, 0, 0, 1] : Fin 5 → k)) hq
  norm_num [Hstar, xP] at h

/-- The highest relation is a nonzero polynomial.
@isnad1 id=ne.0h1v.s6.0c06fbd67190 from=translated src=- shape=dd71b1d9 vocab=b281450c
-/
theorem Hstar_ne_zero : Hstar k ≠ 0 := by
  intro h
  apply p_not_dvd_Hstar k
  rw [h]
  exact dvd_zero _

/-- The independent variable `p` is irreducible, hence relatively prime to `Hstar`.
@isnad1 id=isrelpri.0h1v.s6.24ad9e5dd6c6 from=translated src=- shape=c07b7a8b vocab=72f3aefd
-/
theorem Hstar_relPrime_p : IsRelPrime (Hstar k) (X 0 : P k 5) := by
  have hp : Irreducible (X 0 : P k 5) := by
    apply (MulEquiv.irreducible_iff (finSuccEquiv k 4)).mp
    rw [finSuccEquiv_X_zero]
    exact Polynomial.irreducible_X
  exact (hp.isRelPrime_iff_not_dvd.mpr (p_not_dvd_Hstar k)).symm

/-- The class of `p` is not a zero divisor in the ACTUAL quotient, before domain descent.
@isnad1 id=mem.0h1v.s8.4cd3c3e364ad from=translated src=- shape=b8b67a4e vocab=391ad8f3
-/
theorem gX_zero_mem_nonZeroDivisors : gX k 0 ∈ nonZeroDivisors (G k) :=
  quotient_mem_nonZeroDivisors (Hstar_relPrime_p k)

/-- The canonical map from `G` into its `p`-localization is injective.
@isnad1 id=injectiv.0h2v.s8.fc2e5e7c22a9 from=translated src=- shape=87e2d350 vocab=ac9b1bf3
-/
theorem G_away_injective (S : Type*) [CommRing S] [Algebra (G k) S]
    [IsLocalization.Away (gX k 0) S] : Function.Injective (algebraMap (G k) S) := by
  let : Algebra (P k 5 ⧸ Ideal.span ({Hstar k} : Set (P k 5))) S :=
    ‹Algebra (G k) S›
  let : IsLocalization.Away
      (Ideal.Quotient.mk (Ideal.span ({Hstar k} : Set (P k 5))) (X 0)) S :=
    ‹IsLocalization.Away (gX k 0) S›
  exact quotient_away_injective (Hstar_relPrime_p k) S

/-- A domain certificate for the explicit localized model proves the original `G` a domain.
@isnad1 id=isdomain.0h2v.s7.eca5dcee0f52 from=translated src=- shape=4c6b4ac5 vocab=91495332
-/
theorem G_isDomain_of_away_isDomain (S : Type*) [CommRing S] [Algebra (G k) S]
    [IsLocalization.Away (gX k 0) S] [IsDomain S] : IsDomain (G k) := by
  exact Function.Injective.isDomain (algebraMap (G k) S) (G_away_injective k S)

end Actual

end StableCoordinate.GradedRelationSanity

end

end OAI
