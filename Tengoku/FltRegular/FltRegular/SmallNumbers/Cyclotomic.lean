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
lemma minpoly : minpoly ℤ θ = cyclotomic n ℤ := by
  have := cyclotomic_eq_minpoly (zeta_spec n ℚ K) (NeZero.pos n)
  rw [← (zeta_spec n ℚ K).coe_toInteger] at this
  rw [(minpoly.algebraMap_eq RingOfIntegers.coe_injective θ).symm, this]

variable (n) in
lemma exponent : NumberField.RingOfIntegers.exponent θ = 1 := by
  simp [NumberField.RingOfIntegers.exponent_eq_one_iff, ← ((zeta_spec n ℚ K).integralPowerBasis).adjoin_gen_eq_top]

set_option backward.isDefEq.respectTransparency false in
lemma ne_dvd_exponent (p : ℕ) [hp : Fact p.Prime] : ¬ (p ∣ NumberField.RingOfIntegers.exponent θ) := by
  simpa [exponent, dvd_one] using hp.1.ne_one

variable (n)

variable [hn : Fact (Nat.Prime n)]

end IsCyclotomicExtension.Rat
-- Tengoku: root names of this library moved to Tengoku.FltRegular so they do not collide with other libraries (generated)
