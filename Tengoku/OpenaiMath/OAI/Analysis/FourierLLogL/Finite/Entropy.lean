import Tengoku.OpenaiMath.OAI.Analysis.FourierLLogL.Finite.Law
/-! # Finite conditional entropy -/
open Function Set Filter
open scoped BigOperators
noncomputable section

namespace OAI

namespace FourierLLogL.Law
universe u v w w'
variable {α : Type u} {β : Type v} {γ : Type w} {η : Type w'}
  [Fintype α] [Fintype β] [Fintype γ] [Fintype η]

open Real

/-- cross entropy (only meaningful for comparison positive on support).-/
def crossE (P : Law α) (q : α → ℝ) : ℝ := P.Ex fun x => -log (q x)

def entropy (P : Law α) : ℝ := crossE P P

/--
@isnad1 id=eq.0h2v.s5.dc7cbef47029 from=translated src=- shape=1c4f66de vocab=bda298a1
-/
lemma entropy_formula (P : Law α) : P.entropy = ∑ x, negMulLog (P x) := by
  simp only [entropy,crossE,Ex,negMulLog,mul_neg,neg_mul]

/--
@isnad1 id=le.0h2v.s4.68da24aadfef from=translated src=- shape=38fc717e vocab=97ca86e8
-/
lemma entropy_nonneg (P : Law α) : 0 ≤ P.entropy := by
  rw [entropy_formula]
  exact Finset.sum_nonneg fun x _ => negMulLog_nonneg (P.nonneg _) (P.le_one _)

/-- Positivity on support condition.-/
def dominated (P Q : Law α) : Prop := ∀ x, 0 < P x → 0 < Q x

/--
@isnad1 id=dominate.0h2v.s3.022f4bc90144 from=translated src=- shape=82448d51 vocab=6f427292
-/
lemma dominated_refl (P : Law α) : P.dominated P := fun _ h => h

/--
@isnad1 id=dominate.1h5v.s5.f46ff3857bbb from=translated src=- shape=aab161c2 vocab=c2acd558
-/
lemma dominated_send {P Q : Law α} (h : P.dominated Q) (X : α → β) :
    (P.send X).dominated (Q.send X) := by
  intro x hx
  obtain ⟨y,rfl,hy⟩ := (send_pos_iff P X x).mp hx
  exact Q.send_pos X (h y hy)

def kl (P Q : Law α) : ℝ := P.crossE Q - P.entropy

/--
@isnad1 id=le.3h3v.s6.7a6e471b3a40 from=translated src=- shape=36786b06 vocab=5f342ade
-/
lemma entropy_le_cross_aux (P : Law α) (q : α → ℝ)
    (h0 : ∀ x, 0 ≤ q x) (ht : ∑ x, q x ≤ 1) (h : ∀ x, 0 < P x → 0 < q x) :
    P.entropy ≤ P.crossE q := by
  have H (x : α) :
      P x * (-log (P x)) - P x * (-log (q x)) ≤ q x - P x := by
    obtain heq|hp := eq_or_lt_of_le (P.nonneg x)
    · simpa [← heq] using h0 x
    have he := Real.log_le_sub_one_of_pos (div_pos (h x hp) hp)
    rw [log_div (h x hp).ne' hp.ne'] at he
    have HH := mul_le_mul_of_nonneg_right he hp.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at HH
    linarith
  have HH := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => H x)
  simp_rw [Finset.sum_sub_distrib, P.total] at HH
  unfold entropy crossE Ex; linarith

/--
@isnad1 id=le.1h3v.s5.bda4c19e9475 from=translated src=- shape=a9c9a147 vocab=d7ce593c
-/
lemma kl_nonneg {P Q : Law α} (h : P.dominated Q) : 0 ≤ P.kl Q :=
  sub_nonneg.mpr (entropy_le_cross_aux P Q Q.nonneg Q.total.le h)

/--
@isnad1 id=eq.0h1v.s4.66a4e4d47ed3 from=translated src=- shape=5b4618b6 vocab=670f9b89
-/
lemma entropy_uniform [Nonempty α] :
    (uniform α).entropy = log (Fintype.card α : ℝ) := by
  unfold entropy crossE
  simp_rw [uniform_apply, log_inv, neg_neg, Ex_const]

/--
@isnad1 id=le.0h2v.s4.614579461518 from=translated src=- shape=31335dc0 vocab=7f9d5a85
-/
lemma entropy_le_log_card (P : Law α) :
    P.entropy ≤ log (Fintype.card α : ℝ) := by
  obtain ⟨x,_⟩ := P.mem_nonempty
  have : Nonempty α := ⟨x⟩
  have h : P.dominated (uniform α) := by intro x _; rw [uniform_apply]; positivity
  have hi := kl_nonneg h
  unfold kl crossE at hi
  simp_rw [uniform_apply, log_inv, neg_neg, Ex_const] at hi
  exact sub_nonneg.mp hi

/--
@isnad1 id=eq.0h2v.s4.cb784ea0a43c from=translated src=- shape=8eeced41 vocab=e920bd27
-/
lemma entropy_point (x : α) : (point x).entropy = 0 := by
  classical
  simp only [entropy, crossE, Ex_point, point_apply, ite_true, log_one, neg_zero]

/-- Shannon entropy of an observable on the finite law P.-/
def H (P : Law α) (X : α → β) : ℝ := (P.send X).entropy

/-- Conditional entropy H(X|W).-/
def Hcond (P : Law α) (X : α → β) (W : α → γ) : ℝ :=
  P.H (fun x => (X x, W x)) - P.H W

/--
@isnad1 id=eq.0h2v.s4.9c11416d1987 from=translated src=- shape=74c0fe38 vocab=11156eb3
-/
lemma H_self (P : Law α) : P.H (fun x => x) = P.entropy := by rw [H,send_id]

/--
@isnad1 id=le.0h4v.s5.4fd17e9aaded from=translated src=- shape=cb76ceeb vocab=027f569c
-/
lemma H_nonneg (P : Law α) (X : α → β) : 0 ≤ P.H X := entropy_nonneg _

/--
@isnad1 id=le.0h4v.s5.39834213bdd3 from=translated src=- shape=a930e9e3 vocab=ffcc9bb7
-/
lemma H_card (P : Law α) (X : α → β) : P.H X ≤ log (Fintype.card β : ℝ) :=
  entropy_le_log_card _

/--
@isnad1 id=eq.0h4v.s5.d98ffcb9c38d from=translated src=- shape=a47ae4cd vocab=f6c8c7be
-/
lemma H_log (P : Law α) (X : α → β) :
    P.H X = P.Ex (fun x => -log (P.send X (X x))) := by rw [H,entropy,crossE,Ex_send]

/--
@isnad1 id=eq.1h5v.s6.315cc3ab9f65 from=translated src=- shape=a600215a vocab=751e18dc
-/
lemma H_congr_mem (P : Law α) {X Y : α → β} (h : ∀ x, 0 < P x → X x = Y x) :
    P.H X = P.H Y := congrArg entropy (P.send_congr_mem h)

/--
@isnad1 id=eq.0h6v.s5.09923731c449 from=translated src=- shape=d42c5a63 vocab=1497f353
-/
lemma H_send (P : Law α) (X : α → β) (Y : β → γ) :
    (P.send X).H Y = P.H (fun x => Y (X x)) := by rw [H, H, send_send]

/-- If two observables induce the same partition, their entropies coincide.
@isnad1 id=eq.1h6v.s6.30d5a77cdf32 from=translated src=- shape=c4adbb33 vocab=43eb7131
-/
lemma H_partition (P : Law α) {X : α → β} {Y : α → γ}
    (h : ∀ x y, X x = X y ↔ Y x = Y y) : P.H X = P.H Y := by
  have hh (x : α) : P.send X (X x) = P.send Y (Y x) := by
    rw [send_apply, send_apply]
    congr 1
    ext y; exact h _ _
  simp_rw [H_log, hh]

/--
@isnad1 id=eq.0h6v.s6.8442835f08de from=translated src=- shape=19963ff4 vocab=e13a878b
-/
lemma H_pair_rev (P : Law α) (X : α → β) (W : α → γ) :
    P.H (fun a => (X a, W a)) = P.H (fun a => (W a, X a)) :=
  P.H_partition (fun x y => by simp [and_comm])

/--
@isnad1 id=eq.0h4v.s5.99d5081085d7 from=translated src=- shape=0e865f32 vocab=43eb7131
-/
lemma H_constant (P : Law α) (b : β) : P.H (fun _ => b) = 0 := by
  have h : P.send (fun _ => b) = point b := by
    apply ext_of_Ex; intro f
    rw [Ex_send, Ex_point, Ex_const]
  rw [H,h,entropy_point]

/--
@isnad1 id=eq.0h6v.s5.88d016863e7e from=translated src=- shape=ab9d7b84 vocab=2c92c991
-/
lemma Hcond_constant (P : Law α) (X : α → β) (b : γ) :
    P.Hcond X (fun _ => b) = P.H X := by
  rw [Hcond,H_constant,sub_zero]
  exact P.H_partition (fun x y => by simp)

/--
@isnad1 id=eq.0h8v.s6.af90194a4a28 from=translated src=- shape=d0d39b92 vocab=eb10ab40
-/
lemma Hcond_send (P : Law α) (X : α → β) (Y : β → γ) (W : β → η) :
    (P.send X).Hcond Y W = P.Hcond (fun x => Y (X x)) (fun x => W (X x)) := by
  unfold Hcond; rw [H_send, H_send]

/--
@isnad1 id=eq.0h6v.s6.b71900d0a470 from=translated src=- shape=6c8ecf54 vocab=c6c0d39e
-/
lemma H_pair_chain (P : Law α) (X : α → β) (W : α → γ) :
    P.H (fun x => (X x,W x)) = P.H W + P.Hcond X W := by unfold Hcond; ring

/--
@isnad1 id=eq.0h6v.s6.bd688a2fb066 from=translated src=- shape=ceca6d5d vocab=b53befec
-/
lemma Hcond_log (P : Law α) (X : α → β) (W : α → γ) :
    P.Hcond X W = P.Ex (fun x => -log ((P.after W (W x)).send X (X x))) := by
  unfold Hcond
  simp_rw [H_log, ← Ex_sub]
  apply Ex_congr_mem
  intro x hx
  have h1 := send_pos P W hx
  have h2 := send_pos _ X (P.after_self_pos W hx)
  rw [joint_after, log_mul h1.ne' h2.ne']
  ring

/--
@isnad1 id=eq.0h6v.s6.95fa48927886 from=translated src=- shape=81399502 vocab=3e18e338
-/
lemma Hcond_after (P : Law α) (X : α → β) (W : α → γ) :
    P.Hcond X W = (P.send W).Ex fun w => (P.after W w).H X := by
  rw [Hcond_log]
  simp_rw [H_log]
  exact (P.after_Ex_sum W (fun w x => -log ((P.after W w).send X (X x)))).symm

/--
@isnad1 id=le.0h6v.s5.e660a77f0f53 from=translated src=- shape=26e29357 vocab=f1050db6
-/
lemma Hcond_nonneg (P : Law α) (X : α → β) (W : α → γ) :
    0 ≤ P.Hcond X W := by
  rw [Hcond_after]
  exact Ex_nonneg _ fun w => H_nonneg _ _

/--
@isnad1 id=eq.1h6v.s6.c9db16e48e0d from=translated src=- shape=68b19e31 vocab=6d5794fa
-/
lemma Hcond_determined (P : Law α) {X : α → β} {W : α → γ}
    (h : ∀ x y, W x = W y → X x = X y) : P.Hcond X W = 0 :=
  sub_eq_zero.mpr (P.H_partition fun x y => by simp; exact fun hh => h x y hh)

/--
@isnad1 id=le.1h6v.s6.881f12feb4b3 from=translated src=- shape=3d4c41be vocab=027f569c
-/
lemma H_le_of_determined (P : Law α) {X : α → β} {W : α → γ}
    (h : ∀ x y, W x = W y → X x = X y) : P.H X ≤ P.H W := by
  have h1 := P.Hcond_nonneg W X
  have h2 := P.Hcond_determined h
  rw [Hcond,P.H_pair_rev] at h1; rw [Hcond] at h2; linarith

/--
@isnad1 id=le.0h6v.s5.45f8277d8136 from=translated src=- shape=af522e08 vocab=4e2b118c
-/
lemma Hcond_le_H (P : Law α) (X : α → β) (W : α → γ) :
    P.Hcond X W ≤ P.H X := by
  have H1 : P.H X = (P.send W).Ex fun w => ((P.after W w).send X).crossE (P.send X) := by
    rw [H_log]
    simp_rw [crossE,Ex_send]
    have hh := (P.after_Ex_sum W (fun _ x => -log ((P.send X) (X x)))).symm
    rwa [Ex_send] at hh

  rw [H1,Hcond_after]
  refine Ex_mono_mem _ ?_
  intro w hw
  apply entropy_le_cross_aux
  · exact (send P X).nonneg
  · exact (send P X).total.le
  intro x hx
  obtain ⟨a,rfl,ha⟩ := (send_pos_iff _ _ _).mp hx
  exact send_pos _ _ ((after_mem hw).mp ha).2

/--
@isnad1 id=eq.0h8v.s6.5a3c2b110447 from=translated src=- shape=edf48bc1 vocab=e13a878b
-/
lemma H_associate (P : Law α) (X : α → β) (Y : α → γ) (Z : α → η) :
    P.H (fun x => ((X x,Y x),Z x)) = P.H (fun x => (X x,(Y x,Z x))) :=
  P.H_partition (fun x y => by simp [and_assoc])

/--
@isnad1 id=eq.0h8v.s6.782e17b5d6fe from=translated src=- shape=24b4bfbe vocab=a314f6c0
-/
lemma Hcond_chain (P : Law α) (X : α → β) (Y : α → γ) (Z : α → η) :
    P.Hcond (fun x => (X x,Y x)) Z =
      P.Hcond X (fun x => (Y x,Z x)) + P.Hcond Y Z := by
  unfold Hcond
  rw [H_associate]; ring

/--
@isnad1 id=eq.0h8v.s6.d32b3d8b1085 from=translated src=- shape=ff038683 vocab=b0976302
-/
lemma Hcond_after_cond (P : Law α) (X : α → β) (Y : α → γ) (Z : α → η) :
    P.Hcond X (fun x => (Y x,Z x)) = (P.send Z).Ex fun z => (P.after Z z).Hcond X Y := by
  have h := P.Hcond_chain X Y Z
  have h2 :
      (P.send Z).Ex (fun z => (P.after Z z).Hcond X Y) =
        P.Hcond (fun x => (X x,Y x)) Z - P.Hcond Y Z := by
    rw [Hcond_after, Hcond_after, ← Ex_sub]
    rfl
  linarith

/-- Conditioning reduces entropy.
@isnad1 id=le.0h8v.s6.5d094b1122a2 from=translated src=- shape=2dc1d900 vocab=b53cefb1
-/
lemma Hcond_refine (P : Law α) (X : α → β) (Y : α → γ) (Z : α → η) :
    P.Hcond X (fun x => (Y x,Z x)) ≤ P.Hcond X Z := by
  rw [Hcond_after_cond, Hcond_after]
  exact Ex_mono _ fun _ => Hcond_le_H _ _ _

/--
@isnad1 id=eq.1h8v.s6.192388d01c1e from=translated src=- shape=e77179ee vocab=6d5794fa
-/
lemma Hcond_right_partition (P : Law α) (X : α → β) {Y : α → γ} {Z : α → η}
    (h : ∀ a b, Y a = Y b ↔ Z a = Z b) : P.Hcond X Y = P.Hcond X Z := by
  unfold Hcond
  rw [H_partition _ h]
  congr 1
  apply P.H_partition
  intro a b; simp [h]

/--
@isnad1 id=le.1h8v.s6.f663076d4305 from=translated src=- shape=c5fc9a65 vocab=f1050db6
-/
lemma Hcond_antitone (P : Law α) (X : α → β) {Y : α → γ} {Z : α → η}
    (h : ∀ a b, Y a = Y b → Z a = Z b) : P.Hcond X Y ≤ P.Hcond X Z := by
  rw [Hcond_right_partition (Z:=fun x => (Y x,Z x)) P X (fun a b => by simp; exact h a b)]
  exact Hcond_refine P X _ _

/--
@isnad1 id=le.0h8v.s6.58cfdbe90b60 from=translated src=- shape=085b0953 vocab=f1886a57
-/
lemma Hcond_subadd (P : Law α) (X : α → β) (Y : α → γ) (Z : α → η) :
    P.Hcond (fun x => (X x,Y x)) Z ≤ P.Hcond X Z + P.Hcond Y Z := by
  rw [Hcond_chain]
  gcongr
  exact Hcond_refine P _ _ _

/--
@isnad1 id=eq.0h4v.s5.818975fcbf54 from=translated src=- shape=c4bd524c vocab=e2eb7ed0
-/
lemma entropy_withNext (P : Law α) (k : α → Law β) :
    (P.withNext k).entropy = P.entropy + P.Ex (fun x => (k x).entropy) := by
  simp only [entropy_formula, Ex, Fintype.sum_prod_type, withNext_apply]
  simp_rw [negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  simp only [Law.total, one_mul]

/--
@isnad1 id=eq.0h4v.s5.d79639072f46 from=translated src=- shape=f1c8f5ff vocab=a7e88749
-/
lemma entropy_tensorP (P : Law α) (Q : Law β) :
    (P.tensorP Q).entropy = P.entropy + Q.entropy := by
  rw [tensorP, entropy_withNext, Ex_const]

/--
@isnad1 id=eq.0h8v.s6.f92bd28f4a8a from=translated src=- shape=df52feff vocab=48515836
-/
lemma H_tensorP (P : Law α) (Q : Law β) (X : α → γ) (Y : β → η) :
    (P.tensorP Q).H (fun x => (X x.1,Y x.2)) = P.H X + Q.H Y := by
  unfold H; rw [send_tensorP, entropy_tensorP]

end FourierLLogL.Law

end OAI
