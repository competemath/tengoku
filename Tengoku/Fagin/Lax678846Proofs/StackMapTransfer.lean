import Tengoku.Fagin.Lax979537Proofs.StackProgram

namespace Lax678846Proofs.StackMapTransfer

open Lax979537Proofs.StackProgram

variable {K Aux : Type} {Γ : K → Type} [DecidableEq K]

def read (src : K) : Program Γ (Aux × Option (Γ src)) :=
  .atom (.pop src (fun s b => (s.1, b)))

def body (src dst : K) (f : Γ src → Γ dst) (zero : Γ dst) :
    Program Γ (Aux × Option (Γ src)) :=
  .seq (.atom (.push dst (fun s => s.2.elim zero f))) (read src)

def loop (src dst : K) (f : Γ src → Γ dst) (zero : Γ dst) :
    Program Γ (Aux × Option (Γ src)) :=
  .loop (fun s => s.2.isSome) (body src dst f zero)

/-- Move a stack through a letter map, reversing its order. In particular,
this converts Boolean input to the verifier's own input alphabet.-/
def transfer (src dst : K) (f : Γ src → Γ dst) (zero : Γ dst) :
    Program Γ (Aux × Option (Γ src)) :=
  .seq (read src) (loop src dst f zero)

def working (base : ∀ k, List (Γ k)) (src dst : K)
    (xs : List (Γ src)) (ys : List (Γ dst)) (a : Aux) (scratch : Option (Γ src)) :
    Store Γ (Aux × Option (Γ src)) :=
  ⟨(a, scratch), Function.update (Function.update base src xs) dst ys⟩

/--
@isnad1 id=eq.1h10v.s7.17c7a34e997b from=translated src=- shape=31184abb vocab=9d5fcc8b
-/
theorem pop_working (base : ∀ k, List (Γ k)) (src dst : K)
    (hne : src ≠ dst) (xs : List (Γ src)) (ys : List (Γ dst))
    (a : Aux) (scratch : Option (Γ src)) :
    Op.apply (.pop src (fun s : Aux × Option (Γ src) => fun b => (s.1, b)))
      (working base src dst xs ys a scratch) =
      working base src dst xs.tail ys a xs.head? := by
  apply Store.ext
  · simp [Op.apply, working, hne]
  · funext k
    by_cases hs : k = src
    · subst k; simp [Op.apply, working, hne]
    · by_cases hd : k = dst
      · subst k; simp [Op.apply, working, Ne.symm hne]
      · simp [Op.apply, working, hs, hd, hne]

/--
@isnad1 id=eq.0h12v.s7.cac79abcc5fe from=translated src=- shape=743e09b5 vocab=a97caec0
-/
theorem push_working (base : ∀ k, List (Γ k)) (src dst : K)
    (f : Γ src → Γ dst) (zero : Γ dst)
    (xs : List (Γ src)) (ys : List (Γ dst)) (a : Aux) (b : Γ src) :
    Op.apply (.push dst (fun s : Aux × Option (Γ src) => s.2.elim zero f))
      (working base src dst xs ys a (some b)) =
      working base src dst xs (f b :: ys) a (some b) := by
  apply Store.ext
  · rfl
  · funext k
    by_cases hd : k = dst
    · subst k; simp [Op.apply, working]
    · simp [Op.apply, working, hd]

end Lax678846Proofs.StackMapTransfer
