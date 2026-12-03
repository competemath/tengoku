/- The module with the real theorems of the streaming test. It imports the parts; the statements are
written out again here, by hand, exactly as in the generator run. -/
import Stepper
import EmitDefs
import PartsA
import PartsB
import PartsC
import PartsD
import PartsE
import PartsR
set_option stepper.verbose true

-- 1. by name
theorem ED.a : ED.U.even (ED.U.pow2 9) = true := ED.a._stepped
#print axioms ED.a

-- 2. unchanged source: the tactic finds the imported pieces
set_option stepper.enable true in
theorem ED.b : (ED.run (ED.upto 300) ⟨0, 0⟩).total = 44850 ∧ (ED.run (ED.upto 300) ⟨0, 0⟩).odd = 150 := by decide +kernel
#print axioms ED.b

set_option stepper.enable true in
theorem ED.c : (ED.run (ED.upto 40) ⟨0, 0⟩).odd + (ED.U.pow2 3).toNat = 28 := by decide +kernel
#print axioms ED.c

theorem ED.e : ED.U.pow2 4 ≠ ED.U.add (ED.U.pow2 3) (ED.U.pow2 2) := ED.e._stepped
#print axioms ED.e

-- 3. the refused one: no pieces were written, so the original proof does the work
theorem ED.r : ED.viaRec 3000 = 6000 := by decide +kernel
#print axioms ED.r

-- 4. a statement that differs from the one the pieces were made for is not confused with them:
--    `ED.d._stepped` exists (imported, for `pow2 4`), the theorem says `pow2 5`. The imported pieces must
--    not be used; the tactic tries to step it itself (its piece names clash with the imported ones, so
--    it refuses) and the stock proof is kept.
set_option stepper.enable true in
theorem ED.d : ED.U.even (ED.U.pow2 5) = true := by decide +kernel
#print axioms ED.d
