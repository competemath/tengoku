import Tengoku.Fagin.Lax678846Proofs.TMComputable
import Tengoku.Fagin.Lax678846Proofs.StackSum
import Tengoku.Fagin.Lax678846Proofs.StackBitTransfer
import Tengoku.Fagin.Lax979537Proofs.StackOutput

namespace Lax678846Proofs.MachineComposition

open Turing Lax979537Proofs.StackProgram

abbrev Port (a b : FinTM2) := a.K ⊕ (Unit ⊕ b.K)
abbrev Alphabet (a b : FinTM2) : Port a b → Type := Sum.elim a.Γ (Sum.elim (fun _ => Bool) b.Γ)
abbrev State (a b : FinTM2) :=
  ((a.σ × Option a.Λ) × (b.σ × Option b.Λ)) × Option Bool

def initial (a b : FinTM2) : State a b := ((TMComputable.initial a, TMComputable.initial b), none)
def input (a b : FinTM2) : Port a b := .inl a.k₀
def middleOut (a b : FinTM2) : Port a b := .inl a.k₁
def buffer (a b : FinTM2) : Port a b := .inr (.inl ())
def middleIn (a b : FinTM2) : Port a b := .inr (.inr b.k₀)
def output (a b : FinTM2) : Port a b := .inr (.inr b.k₁)

noncomputable def first (a b : FinTM2) : Program (Alphabet a b) (State a b) :=
  StackSum.rename Sum.inl (StackControl.extend (StackControl.extend (TMComputable.program a)))

noncomputable def second (a b : FinTM2) : Program (Alphabet a b) (State a b) :=
  StackSum.rename Sum.inr (StackSum.rename Sum.inr
    (StackControl.extend (StackControl.right (TMComputable.program b))))

def move (a b : FinTM2) (ea : a.Γ a.k₁ ≃ Bool) (eb : b.Γ b.k₀ ≃ Bool) :
    Program (Alphabet a b) (State a b) :=
  .seq (StackBitTransfer.transfer (middleOut a b) (buffer a b) ea id)
    (StackBitTransfer.transfer (buffer a b) (middleIn a b) (Equiv.refl Bool) eb.symm)

noncomputable def program (a b : FinTM2) (ea : a.Γ a.k₁ ≃ Bool) (eb : b.Γ b.k₀ ≃ Bool) :
    Program (Alphabet a b) (State a b) :=
  .seq (first a b) (.seq (move a b ea eb) (second a b))

end Lax678846Proofs.MachineComposition
