import Tengoku.FltAnthropic.Definitions.Def_FrobeniusDensity_DegOneAsymptotic
import Tengoku.Seed.RingTheory.DedekindDomain.Factorization
import Tengoku.Seed.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Tengoku.Seed.Data.ZMod.QuotientRing

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

set_option autoImplicit false

namespace FrobeniusDensity

open NumberField Ideal IsDedekindDomain UniqueFactorizationMonoid

/--
@isnad1 id=eq.0h1v.s4.ebced7ac0c8f from=translated src=- shape=7ccdb69f vocab=137fb32d
-/
theorem card_quotient_ratPrimeIdeal (ℓ : ℕ) :
    Nat.card (ℤ ⧸ ratPrimeIdeal ℓ) = ℓ := by
  rw [ratPrimeIdeal, Nat.card_congr (Int.quotientSpanNatEquivZMod ℓ).toEquiv, Nat.card_zmod]

/--
@isnad1 id=eq.0h3v.s6.44a5cf5bdbda from=translated src=- shape=843a6140 vocab=aa233527
-/
theorem card_quotient_under_int {L : Type*} [Field L] [NumberField L] {ℓ : ℕ}
    (Q : Ideal (𝓞 L)) [Q.LiesOver (ratPrimeIdeal ℓ)] :
    Nat.card (ℤ ⧸ Q.under ℤ) = ℓ := by
  rw [← Q.over_def (ratPrimeIdeal ℓ), card_quotient_ratPrimeIdeal]

section Ramified

variable {K : Type*} [Field K] [NumberField K]

variable (L : Type*) [Field L] [NumberField L]

end Ramified

section DegOneCount

variable (K : Type*) [Field K] [NumberField K]

omit [NumberField K] in
/--
@isnad1 id=eq.1h2v.s4.8f0e32ff1563 from=translated src=- shape=39644e7c vocab=9675fc5e
-/
theorem degOneCount_of_not_prime {ℓ : ℕ} (hℓ : ¬ ℓ.Prime) : degOneCount K ℓ = 0 := by
  rw [degOneCount, ite_eq_right hℓ]

omit [NumberField K] in
/--
@isnad1 id=eq.1h2v.s7.24f9fe30dc25 from=translated src=- shape=5201a7d5 vocab=a4c8a6ff
-/
theorem degOneCount_of_prime {ℓ : ℕ} (hℓ : ℓ.Prime) :
    degOneCount K ℓ
      = {𝔮 ∈ (ratPrimeIdeal ℓ).primesOver (𝓞 K) | Nat.card ((𝓞 K) ⧸ 𝔮) = ℓ}.ncard := by
  rw [degOneCount, ite_eq_left hℓ]

end DegOneCount

section Frob

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

variable (L)

end Frob

end FrobeniusDensity
