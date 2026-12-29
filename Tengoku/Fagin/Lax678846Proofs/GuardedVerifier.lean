import Tengoku.Fagin.Lax678846Proofs.TMComputable
import Tengoku.Fagin.Lax678846Proofs.StackControl
import Tengoku.Fagin.Lax979537Proofs.PolynomialBounds

namespace Lax678846Proofs.GuardedVerifier

open Turing Lax979537Proofs.StackProgram

def encode {α : Type} (ea : α → List Bool) (a : Bool × α) : List Bool := a.1 :: ea a.2

variable {α : Type} {ea : α → List Bool} {V : α → Bool}

def initial (h : TM2ComputableInPolyTime ea (fun b => [b]) V) := (TMComputable.initial h.tm, true)

def readFlag (h : TM2ComputableInPolyTime ea (fun b => [b]) V) :
    Program h.tm.Γ ((h.tm.σ × Option h.tm.Λ) × Bool) :=
  .atom (.pop h.tm.k₀ (fun s b => (s.1, (b.map h.inputAlphabet).getD false)))

def finish (h : TM2ComputableInPolyTime ea (fun b => [b]) V) :
    Program h.tm.Γ ((h.tm.σ × Option h.tm.Λ) × Bool) :=
  .seq (.atom (.pop h.tm.k₁ (fun s b => (s.1, s.2 && (b.map h.outputAlphabet).getD false))))
    (.seq (.atom (.push h.tm.k₁ (fun s => h.outputAlphabet.symm s.2)))
      (.atom (.load (fun _ => initial h))))

noncomputable def program (h : TM2ComputableInPolyTime ea (fun b => [b]) V) :
    Program h.tm.Γ ((h.tm.σ × Option h.tm.Λ) × Bool) :=
  .seq (readFlag h) (.seq (StackControl.extend (TMComputable.program h.tm)) (finish h))

/--
@isnad1 id=executes.0h6v.s10.4f6ff407048f from=translated src=- shape=9e59d71b vocab=ec529a6f
-/
theorem readFlag_executes (h : TM2ComputableInPolyTime ea (fun b => [b]) V) (a : α) (flag : Bool) :
    Executes (readFlag h) (ioStore h.tm.k₀ (initial h) ((encode ea (flag,a)).map h.inputAlphabet.symm))
      (ioStore h.tm.k₀ (TMComputable.initial h.tm, flag) ((ea a).map h.inputAlphabet.symm)) 1 := by
  have he : Op.apply (.pop h.tm.k₀
      (fun s : (h.tm.σ × Option h.tm.Λ) × Bool => fun b => (s.1, (b.map h.inputAlphabet).getD false)))
      (ioStore h.tm.k₀ (initial h) ((encode ea (flag,a)).map h.inputAlphabet.symm)) =
      ioStore h.tm.k₀ (TMComputable.initial h.tm, flag) ((ea a).map h.inputAlphabet.symm) := by
    apply Store.ext
    · simp [Op.apply, ioStore, encode, initial]
    · funext key
      by_cases hk : key = h.tm.k₀
      · subst key; simp [Op.apply, ioStore, encode]
      · simp [Op.apply, ioStore, hk]
  rw [← he]
  exact Executes.atom _ _

/--
@isnad1 id=executes.0h6v.s10.f479c6dcf905 from=translated src=- shape=20bfc6ac vocab=62163e2e
-/
theorem finish_executes (h : TM2ComputableInPolyTime ea (fun b => [b]) V) (flag answer : Bool) :
    Executes (finish h)
      (ioStore h.tm.k₁ (TMComputable.initial h.tm, flag) [h.outputAlphabet.symm answer])
      (ioStore h.tm.k₁ (initial h) [h.outputAlphabet.symm (flag && answer)]) 3 := by
  let s := ioStore h.tm.k₁ (TMComputable.initial h.tm, flag) [h.outputAlphabet.symm answer]
  let pop : Op h.tm.Γ ((h.tm.σ × Option h.tm.Λ) × Bool) :=
    .pop h.tm.k₁ (fun s b => (s.1, s.2 && (b.map h.outputAlphabet).getD false))
  let push : Op h.tm.Γ ((h.tm.σ × Option h.tm.Λ) × Bool) :=
    .push h.tm.k₁ (fun s => h.outputAlphabet.symm s.2)
  let reset : Op h.tm.Γ ((h.tm.σ × Option h.tm.Λ) × Bool) := .load (fun _ => initial h)
  have hh := Executes.seq (Executes.atom pop s)
    (Executes.seq (Executes.atom push (pop.apply s)) (Executes.atom reset (push.apply (pop.apply s))))
  have he : reset.apply (push.apply (pop.apply s)) =
      ioStore h.tm.k₁ (initial h) [h.outputAlphabet.symm (flag && answer)] := by
    apply Store.ext
    · rfl
    · funext key
      by_cases hk : key = h.tm.k₁
      · subst key; simp [pop, push, reset, s, Op.apply, ioStore]
      · simp [pop, push, reset, s, Op.apply, ioStore, hk]
  rw [he] at hh
  exact hh

end Lax678846Proofs.GuardedVerifier
