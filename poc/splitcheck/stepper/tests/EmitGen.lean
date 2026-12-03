/- The generator run of the streaming test (run_tests.sh puts the scratch directory into the commands).
Small blocks everywhere, so that several parts are written, and the stack and the values go to disk and back. -/
import Stepper
import EmitDefs
set_option stepper.verbose true
set_option stepper.chunk 50
set_option stepper.valChunk 8
set_option stepper.partBytes 20000
set_option stepper.stackBlock 20
set_option stepper.valCache 2

-- unary numbers: deep recursion (the stack is written to disk), named values
step_emit ED.a "@DIR@" PartsA : ED.U.even (ED.U.pow2 9) = true

-- a list, a structure with projections, `if`; shares functions (and so equation lemmas) with the next
step_emit ED.b "@DIR@" PartsB : (ED.run (ED.upto 300) ⟨0, 0⟩).total = 44850 ∧ (ED.run (ED.upto 300) ⟨0, 0⟩).odd = 150

step_emit ED.c "@DIR@" PartsC : (ED.run (ED.upto 40) ⟨0, 0⟩).odd + (ED.U.pow2 3).toNat = 28

-- made for one statement; EmitMain states another one under the same name
step_emit ED.d "@DIR@" PartsD : ED.U.even (ED.U.pow2 4) = true

-- two different named values compared through the derived `DecidableEq` (a small kernel leaf)
step_emit ED.e "@DIR@" PartsE : ED.U.pow2 4 ≠ ED.U.add (ED.U.pow2 3) (ED.U.pow2 2)

-- refused: nothing is written, `PartsR` is an empty module
step_emit ED.r "@DIR@" PartsR : ED.viaRec 3000 = 6000
