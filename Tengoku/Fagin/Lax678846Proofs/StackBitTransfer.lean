import Tengoku.Fagin.Lax678846Proofs.StackMapTransfer
import Tengoku.Fagin.Lax678846Proofs.StackControl
import Tengoku

namespace Lax678846Proofs.StackBitTransfer

open Lax979537Proofs.StackProgram

variable {K Aux : Type} {Γ : K → Type} [DecidableEq K]

def control (src : K) (e : Γ src ≃ Bool) :
    (Aux × Option (Γ src)) ≃ (Aux × Option Bool) :=
  Equiv.prodCongr (Equiv.refl Aux) (Equiv.optionCongr e)

/-- Alphabet conversion using only a Boolean scratch register.-/
def transfer (src dst : K) (e : Γ src ≃ Bool) (f : Bool → Γ dst) :
    Program Γ (Aux × Option Bool) :=
  StackControl.map (control src e)
    (StackMapTransfer.transfer src dst (f ∘ e) (f false))

end Lax678846Proofs.StackBitTransfer
