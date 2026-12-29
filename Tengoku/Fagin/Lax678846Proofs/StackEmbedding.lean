import Tengoku.Fagin.Lax979537Proofs.StackRename

namespace Lax678846Proofs.StackEmbedding

open Lax979537Proofs.StackProgram Lax979537Proofs.StackRename

variable {K L Γ σ : Type} [DecidableEq K] [DecidableEq L]

def rightStore (extra : L → List Γ) (s : Store (fun _ : K => Γ) σ) :
    Store (fun _ : L ⊕ K => Γ) σ := ⟨s.state, Sum.elim extra s.stk⟩

/--
@isnad1 id=executes.1h9v.s6.fdf4d15b12f9 from=translated src=- shape=fafeb56f vocab=16f1b4d4
-/
theorem executes_right {p : Program (fun _ : K => Γ) σ} {s t : Store (fun _ : K => Γ) σ}
    {cost : Nat} (h : Executes p s t cost) (extra : L → List Γ) :
    Executes (rename Sum.inr p) (rightStore extra s) (rightStore extra t) cost := by
  obtain ⟨t', ht, hproj, hframe⟩ := rename_executes (L := L ⊕ K) Sum.inr Sum.inr_injective h
    (rightStore extra s) rfl
  have he : t' = rightStore extra t := by
    apply Store.ext
    · exact congrArg (fun q => q.state) hproj
    · funext key
      cases key with
      | inl k => exact hframe (.inl k) (by simp)
      | inr l => exact congrArg (fun q => q.stk l) hproj
  rwa [he] at ht

/--
@isnad1 id=eq.0h8v.s5.87a418f6d4ed from=translated src=- shape=b0885dee vocab=c3d6e921
-/
theorem rename_comp (f : K → L) {M : Type} (g : L → M)
    (p : Program (fun _ : K => Γ) σ) : rename g (rename f p) = rename (g ∘ f) p := by
  induction p with
  | atom o => cases o <;> rfl
  | seq p q ihp ihq => simp [rename, ihp, ihq]
  | branch b p q ihp ihq => simp [rename, ihp, ihq]
  | loop b p ih => simp [rename, ih]

end Lax678846Proofs.StackEmbedding
