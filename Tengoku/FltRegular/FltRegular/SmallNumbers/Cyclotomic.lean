module

public import Tengoku

import Tengoku.FltRegular.FltRegular.SmallNumbers.PID

/-!
# Principal ideal criteria for cyclotomic fields

This file gives successive polynomial criteria for proving that a cyclotomic ring of integers
is a principal ideal ring.
-/

@[expose] public section
namespace Tengoku.FltRegular end Tengoku.FltRegular open Tengoku.FltRegular 
/--
@isnad1 id=coprime.2h2v.s4.47005f1a9085 from=translated src=- shape=74babeef vocab=cbd0eef3
-/
lemma _root_.Tengoku.FltRegular.uff {n p : ℕ} [hp : Fact p.Prime] (hn : n.Prime) (hpn : p ≠ n) : p.Coprime n :=
  (Nat.coprime_primes hp.1 hn).mpr hpn

open NumberField Module NumberField.InfinitePlace Nat Real RingOfIntegers Finset Multiset
  IsCyclotomicExtension.Rat Polynomial cyclotomic UniqueFactorizationMonoid Ideal

variable {n : ℕ} [NeZero n] {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {n} ℚ K]

local notation "M " K:70 => (4 / π) ^ nrComplexPlaces K *
  ((finrank ℚ K)! / (finrank ℚ K) ^ (finrank ℚ K) * √|discr K|)

namespace IsCyclotomicExtension.Rat

local notation3 "θ" => (zeta_spec n ℚ K).toInteger

variable (n K) in
/--
@isnad1 id=eq.0h2v.s6.bc3ce71a3c67 from=translated src=- shape=e260238e vocab=d4ad259d
-/
lemma minpoly : minpoly ℤ θ = cyclotomic n ℤ := by
  have := cyclotomic_eq_minpoly (zeta_spec n ℚ K) (NeZero.pos n)
  rw [← (zeta_spec n ℚ K).coe_toInteger] at this
  rw [(minpoly.algebraMap_eq RingOfIntegers.coe_injective θ).symm, this]

variable (n) in
/--
@isnad1 id=eq.0h2v.s6.9cdac629ec42 from=translated src=- shape=79b5597d vocab=903afa28
-/
lemma exponent : NumberField.RingOfIntegers.exponent θ = 1 := by
  simp [NumberField.RingOfIntegers.exponent_eq_one_iff, ← ((zeta_spec n ℚ K).integralPowerBasis).adjoin_gen_eq_top]

set_option backward.isDefEq.respectTransparency false in
/--
@isnad1 id=not.0h3v.s6.f035e06139ff from=translated src=- shape=e4ff9605 vocab=dd2548d9
-/
lemma ne_dvd_exponent (p : ℕ) [hp : Fact p.Prime] : ¬ (p ∣ NumberField.RingOfIntegers.exponent θ) := by
  simpa [exponent, dvd_one] using hp.1.ne_one

variable (n)

variable [hn : Fact (Nat.Prime n)]

end IsCyclotomicExtension.Rat
-- Tengoku: root names of this library moved to Tengoku.FltRegular so they do not collide with other libraries (generated)
