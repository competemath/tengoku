/- The route over a compiled environment: the theorem exists already (compiled with the kernel off,
as the pipeline does), `step_theorem` recognises the one-computation proof and adds `<T>._stepped`
with the same statement, checked by the kernel. Expected: two statistics lines, the `#check`, "does
not depend on any axioms", and one refusal for `notOne`. -/
import Stepper
set_option stepper.verbose true
namespace Stress
def spin : Nat → Bool → Bool
  | 0, b => b
  | n+1, true => spin n false
  | n+1, false => spin n true
set_option debug.skipKernelTC true in
theorem spun : spin 20000 true = true := by decide +kernel
theorem viaRfl : spin 200 true = true := rfl
step_theorem spun
step_theorem viaRfl
#check (spun._stepped : spin 20000 true = true)
#print axioms spun._stepped
theorem notOne : spin 2 true = true := by simp [spin]
step_theorem notOne
end Stress
