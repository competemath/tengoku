/-
Copyright (c) 2026 FrenzyMath. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tengoku

/-!
# Nagata's criterion

Let R be an integral domain satisfying ACC on divisibility, and
let p be a prime element such that R[p^{-1}] is a UFD. Then R
is a UFD. The proof uses Kaplansky's theorem: every nonzero
prime ideal of R contains a prime element, obtained by lifting
a prime from the localisation and cancelling powers of p.
-/

noncomputable section
namespace Tengoku.AndersonConjecture end Tengoku.AndersonConjecture open Tengoku.AndersonConjecture 
open Cardinal Ideal Set Pointwise

section Nagata

variable {R₀ : Type*} [CommRing R₀] [IsDomain R₀]

/--
@isnad1 id=le.1h2v.s6.ba690f884d77 from=translated src=- shape=b2c33d8d vocab=10e20316
-/
theorem _root_.Tengoku.AndersonConjecture.nagata_powers_le_nonZeroDivisors (p : R₀) (hp : Prime p) :
    Submonoid.powers p ≤ nonZeroDivisors R₀ :=
  powers_le_nonZeroDivisors_of_noZeroDivisors hp.ne_zero

/-- Key cancellation lemma: if `p` is prime, `p ∤ q`, and `q ∣ a * p ^ n`,
    then `q ∣ a`. We peel off factors of `p` one at a time.
@isnad1 id=dvd.3h5v.s6.83e8469f1af4 from=translated src=- shape=5b909aa4 vocab=0d7be69c
-/
theorem _root_.Tengoku.AndersonConjecture.dvd_of_dvd_mul_prime_pow {p q a : R₀} (hp : Prime p) (hpq : ¬p ∣ q) :
    ∀ n : ℕ, q ∣ a * p ^ n → q ∣ a := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    apply ih
    rw [pow_succ, ← mul_assoc] at h
    obtain ⟨c, hc⟩ := h
    have hpc : p ∣ c := by
      refine (hp.dvd_or_dvd ?_).resolve_left hpq
      exact ⟨a * p ^ n, by rw [mul_comm p, hc]⟩
    obtain ⟨d, rfl⟩ := hpc
    refine ⟨d, mul_right_cancel₀ hp.ne_zero ?_⟩
    rw [hc, mul_assoc, mul_comm p d, ← mul_assoc]

end Nagata

end
-- Tengoku: root names of this library moved to Tengoku.AndersonConjecture so they do not collide with other libraries (generated)
