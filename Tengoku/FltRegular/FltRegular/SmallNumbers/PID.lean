module

public import Tengoku

/-!
# A principal ideal domain criterion for Galois number fields

This file packages a class-number bound and Kummer--Dedekind factorization into a criterion for the
ring of integers of a Galois number field to be a principal ideal domain.
-/

@[expose] public section

open Ideal NumberField Module NumberField.InfinitePlace Nat Real

variable {K : Type*} [Field K] [NumberField K]

local notation "M " K:70 => (4 / π) ^ nrComplexPlaces K *
  ((finrank ℚ K)! / (finrank ℚ K) ^ (finrank ℚ K) * √|discr K|)

namespace RingOfIntegers

end RingOfIntegers
