import Tengoku.OpenaiMath.OAI.Analysis.FourierLLogL.Weak.Cover

noncomputable section
open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology

namespace OAI

namespace FourierLLogL.Weak
open Real
open scoped Classical
variable {f : Torus → ℂ} {n : ℕ} {w : ℝ}

def drag (z : Torus) (f : Torus → ℂ) (x : Torus) := f (z+x)

abbrev Toss (n : ℕ) := Fin n → Bool

def mark (b : Bool) : ℂ := if b then -1 else 1
def slate (f : Torus→ℂ) (z : Fin n → Torus) (c : Toss n) :=
    fun (x : Torus) => (n:ℝ)⁻¹ • ∑ i, mark (c i)*drag (z i) f x

def switch (i : Fin n) : Toss n ≃ Toss n :=
    let w (f : Toss n) (x : Fin n) := if x=i then !f i else f x
    let he : LeftInverse w w := fun c => by
      funext p; by_cases h : p=i <;> simp [w,h]
    ⟨w,w,he,he⟩

def appears (s : Set Torus) (x : Torus) := if x∈s then (1:ℝ) else 0

end FourierLLogL.Weak

end OAI
