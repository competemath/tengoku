import Tengoku
/-! # Finite probability tools used in the compression and the dyadic model -/

open Function Set Filter
open scoped BigOperators
noncomputable section

namespace OAI

namespace FourierLLogL
universe u v w w'

private def lawSet (α : Type u) [Fintype α] : Set (α → ℝ) :=
  {f | (∀ x, 0 ≤ f x) ∧ ∑ x, f x = 1}

abbrev Law (α : Type u) [Fintype α] : Type u := lawSet α

instance {α : Type u} [Fintype α] : FunLike (Law α) α ℝ where
  coe P := P.val
  coe_injective := by aesop

instance {α : Type u} [Fintype α] : CompactSpace (Law α) := by
  apply isCompact_iff_compactSpace.mp
  have hclosed : IsClosed (lawSet α) := by
    have heq : lawSet α =
        (⋂ x, {f : α → ℝ | 0 ≤ f x}) ∩ {f | ∑ x, f x = 1} := by
      ext f
      simp [lawSet]
    rw [heq]
    exact (isClosed_iInter (fun x =>
      isClosed_le continuous_const (continuous_apply x))).inter
      (isClosed_eq (by fun_prop) continuous_const)
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc : IsCompact (Set.Icc (0 : α → ℝ) 1)) hclosed
  intro f hf
  rcases hf with ⟨h0, hsum⟩
  constructor
  · exact fun x => h0 x
  · intro x
    change f x ≤ (1 : ℝ)
    rw [← hsum]
    exact Finset.single_le_sum (fun y _ => h0 y) (Finset.mem_univ x)

namespace Law
variable {α : Type u} {β : Type v} {γ : Type w} {η : Type w'}
  [Fintype α] [Fintype β] [Fintype γ] [Fintype η]

/--
@isnad1 id=eq.1h3v.s5.e9a5acba4351 from=translated src=- shape=2bd411b8 vocab=9229de67
-/
protected lemma ext {P Q : Law α} (h : ∀ x, P x = Q x) : P = Q :=
  DFunLike.ext _ _ h

/--
@isnad1 id=le.0h3v.s5.88ab7f977b51 from=translated src=- shape=01c016c6 vocab=a76a59b7
-/
protected lemma nonneg (P : Law α) (x) : 0 ≤ P x := P.property.1 x

/--
@isnad1 id=eq.0h2v.s5.a937a0cd710b from=translated src=- shape=35a96daa vocab=a8077c9e
-/
protected lemma total (P : Law α) : ∑ x, P x = 1 := P.property.2

/--
@isnad1 id=ex.0h2v.s5.d0af4fb97607 from=translated src=- shape=1d099687 vocab=498444c2
-/
lemma mem_nonempty (P : Law α) : ∃ x, 0 < P x := by
  by_contra! hh
  have hi : ∑ x, P x ≤ 0 := Finset.sum_nonpos fun x _ => hh x
  rw [P.total] at hi; norm_num at hi

def Ex (P : Law α) (f : α → ℝ) : ℝ := ∑ x, P x * f x

/--
@isnad1 id=eq.0h3v.s4.540a889a2cc7 from=translated src=- shape=46664767 vocab=f6d58fc6
-/
lemma Ex_const (P : Law α) (c : ℝ) : P.Ex (fun _ => c) = c := by
  rw [Ex, ← Finset.sum_mul, P.total, one_mul]

/--
@isnad1 id=eq.0h4v.s5.476de0b80c6d from=translated src=- shape=4e012137 vocab=026becc1
-/
lemma Ex_add (P : Law α) (f g : α → ℝ) :
    P.Ex (fun x => f x + g x) = P.Ex f + P.Ex g := by
  simp_rw [Ex, mul_add, Finset.sum_add_distrib]

/--
@isnad1 id=eq.0h4v.s5.17ab06f3b0ad from=translated src=- shape=4e012137 vocab=cd477314
-/
lemma Ex_sub (P : Law α) (f g : α → ℝ) :
    P.Ex (fun x => f x - g x) = P.Ex f - P.Ex g := by
  simp_rw [Ex, mul_sub, Finset.sum_sub_distrib]

/--
@isnad1 id=eq.0h4v.s5.aa9a0ae66d7c from=translated src=- shape=e399dc76 vocab=7c94800a
-/
lemma Ex_mul (P : Law α) (f : α → ℝ) (c : ℝ) :
    P.Ex (fun x => f x * c) = P.Ex f * c := by
  simp_rw [Ex, ← mul_assoc, Finset.sum_mul]

/--
@isnad1 id=eq.0h4v.s5.786ab1110750 from=translated src=- shape=9db2c806 vocab=7c94800a
-/
lemma Ex_lmul (P : Law α) (f : α → ℝ) (c : ℝ) :
    P.Ex (fun x => c * f x) = c * P.Ex f := by
  simpa only [mul_comm c] using Ex_mul P f c

/--
@isnad1 id=eq.0h3v.s5.21aa35fdd204 from=translated src=- shape=3d603cb7 vocab=ce2183e3
-/
lemma Ex_neg (P : Law α) (f : α → ℝ) :
    P.Ex (fun x => -f x) = -P.Ex f := by
  simpa only [neg_one_mul] using Ex_lmul P f (-1)

/--
@isnad1 id=eq.0h5v.s5.11bdf24babf5 from=translated src=- shape=402b4586 vocab=37999429
-/
lemma Ex_finset_sum {ι : Type*} (s : Finset ι) (P : Law α) (f : ι → α → ℝ) :
    P.Ex (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, P.Ex (f i) := by
  unfold Ex
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/--
@isnad1 id=le.1h4v.s6.10bd97266af9 from=translated src=- shape=45305f6a vocab=d7af8562
-/
lemma Ex_mono_mem (P : Law α) {f g : α → ℝ}
    (h : ∀ x, 0 < P x → f x ≤ g x) : P.Ex f ≤ P.Ex g := by
  refine Finset.sum_le_sum fun x _ => ?_
  obtain hP | hP := eq_or_lt_of_le (P.nonneg x)
  · rw [← hP, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h x hP) hP.le

/--
@isnad1 id=le.1h4v.s5.a178de46b2cb from=translated src=- shape=77e73f20 vocab=7ccdeb2e
-/
lemma Ex_mono (P : Law α) {f g : α → ℝ}
    (h : ∀ x, f x ≤ g x) : P.Ex f ≤ P.Ex g := P.Ex_mono_mem fun x _ => h x

/--
@isnad1 id=le.1h3v.s5.707a45d99750 from=translated src=- shape=f996a2b1 vocab=7ccdeb2e
-/
lemma Ex_nonneg (P : Law α) {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ P.Ex f := by
  simpa only [Ex_const] using P.Ex_mono h

/--
@isnad1 id=eq.1h4v.s5.654d25815d85 from=translated src=- shape=45305f6a vocab=82533fff
-/
lemma Ex_congr_mem (P : Law α) {f g : α → ℝ}
    (h : ∀ x, 0 < P x → f x = g x) : P.Ex f = P.Ex g :=
  le_antisymm (P.Ex_mono_mem fun x hx => (h x hx).le)
    (P.Ex_mono_mem fun x hx => (h x hx).ge)

/--
@isnad1 id=ex.0h3v.s5.cae89a3ceefc from=translated src=- shape=384c43de vocab=d7af8562
-/
lemma exists_le_Ex (P : Law α) (f : α → ℝ) : ∃ x, 0 < P x ∧ f x ≤ P.Ex f := by
  by_contra! hh
  obtain ⟨a,ha⟩ := P.mem_nonempty
  have H : P.Ex (fun _ => P.Ex f) < P.Ex f := by
    refine Finset.sum_lt_sum (fun x _ => ?_) ⟨a,Finset.mem_univ _,?_⟩
    · obtain hP | hP := eq_or_lt_of_le (P.nonneg x)
      · rw [← hP,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left (hh x hP).le hP.le
    · exact mul_lt_mul_of_pos_left (hh a ha) ha
  rw [Ex_const] at H
  exact (lt_irrefl _ H)

/--
@isnad1 id=ex.0h3v.s5.83055585df6f from=translated src=- shape=322558de vocab=d7af8562
-/
lemma exists_Ex_le (P : Law α) (f : α → ℝ) : ∃ x, 0 < P x ∧ P.Ex f ≤ f x := by
  obtain ⟨x,hx,h⟩ := P.exists_le_Ex fun x => -f x
  exact ⟨x,hx, by simpa only [Ex_neg, neg_le_neg_iff] using h⟩

open scoped Classical
def prob (P : Law α) (p : α → Prop) : ℝ := P.Ex (fun x => if p x then 1 else 0)

/--
@isnad1 id=eq.0h3v.s5.8883903fe962 from=translated src=- shape=bc078097 vocab=d376814e
-/
lemma prob_eq (P : Law α) (p : α → Prop) [DecidablePred p] :
    P.prob p = ∑ x, if p x then P x else 0 := by simp only [prob, Ex, mul_ite, mul_one, mul_zero]

/--
@isnad1 id=le.0h3v.s4.00c86356f565 from=translated src=- shape=9befd6ab vocab=b5d055a6
-/
lemma prob_nonneg (P : Law α) (p : α → Prop) : 0 ≤ P.prob p :=
  Ex_nonneg P (fun x => by split_ifs <;> norm_num)

/--
@isnad1 id=le.0h3v.s4.087b0e00dc03 from=translated src=- shape=53aae997 vocab=b5d055a6
-/
lemma prob_le_one (P : Law α) (p : α → Prop) : P.prob p ≤ 1 := by
  refine le_trans (b:=P.Ex fun _ => 1) (Ex_mono P fun x => ?_) (P.Ex_const 1).le
  split_ifs <;> norm_num

/--
@isnad1 id=le.0h5v.s5.54c23379dcc0 from=translated src=- shape=b581e7ea vocab=7d68b0d8
-/
lemma mem_le_prob (P : Law α) {p : α → Prop} {x} (h : p x) : P x ≤ P.prob p := by
  rw [prob_eq]
  let f (x : α) := if p x then P x else 0
  have h' (x) : 0 ≤ f x := by unfold f; split_ifs with H; exact P.nonneg _; exact le_rfl
  change P x ≤ ∑ y, f y
  rw [show P x = f x from (ite_eq_left h).symm]
  exact Finset.single_le_sum (fun x _ => h' x) (Finset.mem_univ _)

/--
@isnad1 id=iff.0h3v.s5.472d8c25b34b from=translated src=- shape=82d5620b vocab=222ebf0b
-/
lemma prob_pos_iff (P : Law α) (p : α → Prop) :
    0 < P.prob p ↔ ∃ x, p x ∧ 0 < P x := by
  constructor
  · intro ha
    by_contra! h
    rw [prob_eq] at ha
    refine (not_lt_of_ge (Finset.sum_nonpos fun x _ => ?_) ha)
    split_ifs with hh; exact h _ hh; exact le_rfl
  · rintro ⟨x,hx,h⟩; exact lt_of_lt_of_le h (mem_le_prob P hx)

/--
@isnad1 id=eq.0h3v.s5.cbce4796f1fb from=translated src=- shape=b12b155f vocab=9f7680aa
-/
lemma prob_single (P : Law α) (x : α) : P.prob (· = x) = P x := by simp [prob_eq]

/--
@isnad1 id=eq.0h3v.s5.b0b4e5b76f95 from=translated src=- shape=fa323db0 vocab=413ad69d
-/
lemma prob_compl (P : Law α) (p : α → Prop) : P.prob (fun x => ¬ p x) = 1 - P.prob p := by
  unfold prob
  calc
    _ = P.Ex (fun x => 1-(if p x then 1 else 0)) := by congr 1; funext x; split_ifs <;> simp_all
    _ = _ := by rw [Ex_sub (f:=fun _ => 1), Ex_const]

/--
@isnad1 id=eq.1h3v.s5.d37ea1e5d804 from=translated src=- shape=729e9a01 vocab=f6d58fc6
-/
lemma ext_of_Ex {P Q : Law α} (h : ∀ f : α → ℝ, P.Ex f = Q.Ex f) : P = Q := by
  apply Law.ext; intro x
  have H := h (fun a => if a=x then 1 else 0)
  change P.prob (· = x) = Q.prob (· = x) at H
  simpa only [prob_single] using H

def point (x : α) : Law α := by
  classical
  exact ⟨Pi.single x 1, (fun y => by by_cases h : y = x <;> simp [h]), by simp⟩

/--
@isnad1 id=eq.0h3v.s5.5a81d27b695a from=translated src=- shape=c494b51a vocab=3a1a6701
-/
lemma point_apply (x y : α) [DecidableEq α] :
    point x y = (if y=x then 1 else 0) := by
  classical
  change (point x).val y = _
  by_cases h : y = x <;> simp [point, h]

/--
@isnad1 id=eq.0h3v.s4.174a49d1e25e from=translated src=- shape=cb6f4d61 vocab=d589030c
-/
@[simp] lemma Ex_point (x : α) (f : α → ℝ) : (point x).Ex f = f x := by
  simp [Ex, point_apply]

def uniform (α : Type u) [Fintype α] [Nonempty α] : Law α :=
  ⟨fun _ => (Fintype.card α : ℝ)⁻¹, fun _ => by positivity, by simp [Fintype.card_ne_zero]⟩

/--
@isnad1 id=eq.0h2v.s5.88a71282cf97 from=translated src=- shape=7430ea86 vocab=16c991d4
-/
lemma uniform_apply [Nonempty α] (x : α) : uniform α x = (Fintype.card α : ℝ)⁻¹ := rfl

/-- First draw from P, then apply a channel.-/
def through (P : Law α) (k : α → Law β) : Law β :=
  ⟨fun y => P.Ex (fun x => k x y), fun _ => Ex_nonneg _ (fun x => (k x).nonneg _), by
    simp_rw [← Ex_finset_sum _ P (fun y x => k x y), Law.total, Ex_const]⟩

/--
@isnad1 id=eq.0h5v.s6.fd5f708226c2 from=translated src=- shape=91d35465 vocab=4335681f
-/
lemma through_apply (P : Law α) (k : α → Law β) (y) : P.through k y = P.Ex (fun x => k x y) := rfl

/--
@isnad1 id=eq.0h5v.s5.920378e54998 from=translated src=- shape=bdafee86 vocab=e2d0c841
-/
lemma Ex_through (P : Law α) (k : α → Law β) (f : β → ℝ) :
    (P.through k).Ex f = P.Ex (fun x => (k x).Ex f) := by
  rw [Ex]
  simp_rw [through_apply, ← Ex_mul, ← Ex_finset_sum]
  rfl

/-- First draw from P, then apply a channel, retaining the original.-/
def withNext (P : Law α) (k : α → Law β) : Law (α × β) :=
  ⟨fun z => P z.1 * k z.1 z.2, fun z => mul_nonneg (P.nonneg _) ((k z.1).nonneg _), by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, Law.total, mul_one]⟩

/--
@isnad1 id=eq.0h6v.s6.5aad96be414a from=translated src=- shape=3b29ffeb vocab=02fb62b5
-/
lemma withNext_apply (P : Law α) (k : α → Law β) (a : α) (b : β) :
    P.withNext k (a,b) = P a * k a b := rfl

/--
@isnad1 id=eq.0h5v.s6.46d850727d7a from=translated src=- shape=49dca76a vocab=a8022018
-/
lemma Ex_withNext (P : Law α) (k : α → Law β) (f : α × β → ℝ) :
    (P.withNext k).Ex f = P.Ex (fun x => (k x).Ex (fun y => f (x,y))) := by
  rw [Ex,Fintype.sum_prod_type]
  simp only [Ex, withNext_apply, mul_assoc, Finset.mul_sum]

def tensorP (P : Law α) (Q : Law β) := withNext P (fun _ => Q)

/--
@isnad1 id=eq.0h6v.s6.0d9482540d53 from=translated src=- shape=87aece35 vocab=89a98769
-/
lemma tensorP_apply (P : Law α) (Q : Law β) (a : α) (b : β) :
    P.tensorP Q (a,b) = P a * Q b := rfl

/--
@isnad1 id=eq.0h5v.s5.8b94f9858ef3 from=translated src=- shape=0915b322 vocab=eda8de63
-/
lemma Ex_tensorP (P : Law α) (Q : Law β) (f : α × β → ℝ) :
    (P.tensorP Q).Ex f = P.Ex fun x => Q.Ex fun y => f (x,y) :=
  Ex_withNext _ _ _

/-- Law of a function (random variable).-/
def send (P : Law α) (X : α → β) : Law β := P.through (fun x => point (X x))

/--
@isnad1 id=eq.0h5v.s5.6608ce485fc0 from=translated src=- shape=e077428b vocab=9303c673
-/
lemma send_apply (P : Law α) (X : α → β) (y) : P.send X y = P.prob (fun x => X x = y) := by
  simp_rw [send, through_apply, point_apply, prob, eq_comm]

/--
@isnad1 id=eq.0h5v.s5.d81d5e9573df from=translated src=- shape=6ed29c0f vocab=9dbd438c
-/
lemma Ex_send (P : Law α) (X : α → β) (f : β → ℝ) :
    (P.send X).Ex f = P.Ex fun x => f (X x) := by simp_rw [send, Ex_through, Ex_point]

/--
@isnad1 id=eq.0h6v.s5.4b90f978361d from=translated src=- shape=8bcbde05 vocab=44cc29d8
-/
lemma send_send (P : Law α) (X : α → β) (Y : β → γ) :
    (P.send X).send Y = P.send (fun x => Y (X x)) := by
  apply ext_of_Ex; intro f; simp_rw [Ex_send]

/--
@isnad1 id=eq.0h2v.s4.895bf6aa64b3 from=translated src=- shape=692b8700 vocab=44cc29d8
-/
@[simp] lemma send_id (P : Law α) : P.send (fun x => x) = P := by
  apply ext_of_Ex; intro f; exact Ex_send _ _ _

/--
@isnad1 id=le.0h5v.s5.b0f3e71f494a from=translated src=- shape=b594c2a8 vocab=9a546dd4
-/
lemma le_send (P : Law α) (X : α → β) (x) : P x ≤ P.send X (X x) := by
  rw [send_apply]; exact mem_le_prob P (p:=fun y => X y = X x) rfl

/--
@isnad1 id=lt.1h5v.s6.345a23d0f39f from=translated src=- shape=b80be23c vocab=43f2ceb1
-/
lemma send_pos (P : Law α) (X : α → β) {x} (h : 0 < P x) :
    0 < P.send X (X x) := lt_of_lt_of_le h (le_send P X x)

/--
@isnad1 id=iff.0h5v.s6.7d93a6974a54 from=translated src=- shape=8e47d773 vocab=43f2ceb1
-/
lemma send_pos_iff (P : Law α) (X : α → β) (y) :
    0 < P.send X y ↔ ∃ x, X x = y ∧ 0 < P x := by rw [send_apply]; apply prob_pos_iff

/--
@isnad1 id=eq.1h5v.s6.24cd2155ff09 from=translated src=- shape=ba709ab5 vocab=43f2ceb1
-/
lemma send_congr_mem (P : Law α) {X Y : α → β} (h : ∀ x, 0 < P x → X x = Y x) :
    P.send X = P.send Y := by
  apply ext_of_Ex; intro f
  rw [Ex_send,Ex_send]
  exact Ex_congr_mem _ fun x hx => congrArg f (h x hx)

/--
@isnad1 id=eq.0h4v.s5.1d23f3c86b73 from=translated src=- shape=50efe8d2 vocab=7d107a0f
-/
lemma send_fst_withNext (P : Law α) (k : α → Law β) :
    (P.withNext k).send Prod.fst = P := by
  apply ext_of_Ex; intro f
  simp_rw [Ex_send,Ex_withNext,Ex_const]

/--
@isnad1 id=eq.0h4v.s5.8fd47069f4f6 from=translated src=- shape=46136cd9 vocab=6490443f
-/
lemma send_snd_withNext (P : Law α) (k : α → Law β) :
    (P.withNext k).send Prod.snd = P.through k := by
  apply ext_of_Ex; intro f
  simp_rw [Ex_send,Ex_withNext,Ex_through]

/--
@isnad1 id=eq.0h8v.s6.b567f798dd8b from=translated src=- shape=969a8d30 vocab=e239c949
-/
lemma send_tensorP (P : Law α) (Q : Law β) (X : α → γ) (Y : β → η) :
    (P.tensorP Q).send (fun p => (X p.1, Y p.2)) = (P.send X).tensorP (Q.send Y) := by
  apply ext_of_Ex; intro f
  simp_rw [Ex_tensorP, Ex_send, Ex_tensorP]

/--
@isnad1 id=eq.0h4v.s5.59e86dc423f5 from=translated src=- shape=59696b10 vocab=222dab80
-/
lemma send_fst_tensorP (P : Law α) (Q : Law β) :
    (P.tensorP Q).send Prod.fst = P := send_fst_withNext _ _

/--
@isnad1 id=eq.0h4v.s5.4a0d707f435d from=translated src=- shape=185c2a20 vocab=e05ba1bc
-/
lemma send_snd_tensorP (P : Law α) (Q : Law β) :
    (P.tensorP Q).send Prod.snd = Q := by
  apply ext_of_Ex; intro f
  simp_rw [Ex_send,Ex_tensorP,Ex_const]

/-- Conditional distribution on an event; returns the old law when probability is zero.-/
def condP (P : Law α) (p : α → Prop) : Law α :=
  if hp : 0 < P.prob p then
    ⟨fun x => (if p x then P x else 0) / P.prob p,
      fun x => div_nonneg (by split_ifs; exact P.nonneg _; exact le_rfl) hp.le, by
      rw [← Finset.sum_div, ← prob_eq P p, div_self hp.ne']⟩
  else P

/--
@isnad1 id=eq.1h4v.s6.4b76f8554156 from=translated src=- shape=1a8d4630 vocab=3e26a61a
-/
lemma condP_pos_apply (P : Law α) (p : α → Prop) [DecidablePred p]
    (hp : 0 < P.prob p) (x : α) :
    P.condP p x = (if p x then P x else 0) / P.prob p := by
  unfold condP
  rw [dite_eq_left hp]
  change @ite ℝ (p x) (Classical.propDecidable (p x)) (P x) 0 / P.prob p = _
  by_cases H : p x <;> simp [H]

/--
@isnad1 id=eq.0h4v.s6.f04f6d2361e7 from=translated src=- shape=386664b3 vocab=394f46f3
-/
lemma prob_mul_condP (P : Law α) (p : α → Prop) [DecidablePred p] (x : α) :
    P.prob p * P.condP p x = if p x then P x else 0 := by
  obtain H|H := eq_or_lt_of_le (P.prob_nonneg p)
  · rw [← H, zero_mul]
    split_ifs with h
    · exact (P.nonneg _).antisymm ((mem_le_prob P h).trans H.ge)
    · rfl
  · rw [condP_pos_apply P p H]
    field_simp

/--
@isnad1 id=iff.1h4v.s6.8221d2de3ce0 from=translated src=- shape=f00823ef vocab=6342f9a5
-/
lemma condP_mem {P : Law α} {p : α → Prop} (hp : 0 < P.prob p) {x : α} :
    0 < P.condP p x ↔ p x ∧ 0 < P x := by
  rw [condP_pos_apply P _ hp, lt_div_iff₀ hp, zero_mul]
  split_ifs <;> simp_all

/--
@isnad1 id=eq.0h4v.s6.5654434d1b7e from=translated src=- shape=9e8e13e9 vocab=70f617a5
-/
lemma prob_mul_Ex_condP (P : Law α) (p : α → Prop) [DecidablePred p] (f : α → ℝ) :
    P.prob p * (P.condP p).Ex f = P.Ex fun x => if p x then f x else 0 := by
  unfold Ex
  rw [Finset.mul_sum]
  simp only [← mul_assoc, prob_mul_condP, ite_mul, mul_ite, mul_zero, zero_mul]

/-- Post law after observing W=b.-/
def after (P : Law α) (W : α → β) (b : β) := P.condP (fun x => W x = b)

/--
@isnad1 id=eq.0h6v.s6.8f85d784d7b8 from=translated src=- shape=99a53148 vocab=fcf04722
-/
lemma send_mul_after (P : Law α) (W : α → β) [DecidableEq β] (b : β) (x : α) :
    P.send W b * P.after W b x = if W x = b then P x else 0 := by
  rw [send_apply]
  exact prob_mul_condP _ _ _

/--
@isnad1 id=iff.1h6v.s6.829fd29f5e65 from=translated src=- shape=2d6e4d8c vocab=3281393c
-/
lemma after_mem {P : Law α} {W : α → β} {b : β} (h : 0 < P.send W b) {x : α} :
    0 < P.after W b x ↔ W x = b ∧ 0 < P x :=
  condP_mem (by rwa [send_apply] at h)

/--
@isnad1 id=lt.1h5v.s6.2b4457e5a8a6 from=translated src=- shape=f3bd81ad vocab=ae88bf14
-/
lemma after_self_pos (P : Law α) (W : α → β) {x : α} (hx : 0 < P x) :
    0 < P.after W (W x) x := (after_mem (P.send_pos W hx)).mpr ⟨rfl,hx⟩

/--
@isnad1 id=eq.0h5v.s5.9c9e4d874566 from=translated src=- shape=7ad5a61e vocab=2d30fc24
-/
lemma after_Ex_sum (P : Law α) (W : α → β) (f : β → α → ℝ) :
    (P.send W).Ex (fun w => (P.after W w).Ex (f w)) =
      P.Ex fun x => f (W x) x := by
  unfold Ex
  simp_rw [Finset.mul_sum, ← mul_assoc, send_mul_after]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul]

/--
@isnad1 id=eq.0h4v.s5.146958e4a8ae from=translated src=- shape=45815e37 vocab=7cd964f0
-/
lemma through_after (P : Law α) (W : α → β) :
    (P.send W).through (P.after W) = P := by
  apply ext_of_Ex
  intro f
  rw [Ex_through]
  exact P.after_Ex_sum W (fun _ => f)

/--
@isnad1 id=eq.0h8v.s7.6a5dc8915a2b from=translated src=- shape=9fa074ab vocab=ef32c4c0
-/
lemma joint_after (P : Law α) (X : α → β) (W : α → γ) (x w) :
    P.send (fun a => (X a, W a)) (x,w) = P.send W w * ((P.after W w).send X x) := by
  rw [send_apply P, send_apply (after _ _ _)]
  simp_rw [prob_eq, Finset.mul_sum, mul_ite, mul_zero, send_mul_after]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

/-- All expectations agree iff the law agrees, so matching after a get operation can
be checked by its marginals.
@isnad1 id=eq.1h11v.s7.b7ca4311bb89 from=translated src=- shape=1ceda244 vocab=f2f25fdf
-/
lemma after_send_eq_of_send_pair_eq {P : Law α} {Q : Law η}
    {X : α → β} {W : α → γ} {Y : η → β} {V : η → γ}
    (h : P.send (fun a => (X a, W a)) = Q.send (fun a => (Y a, V a)))
    (w : γ) :
    (P.after W w).send X = (Q.after V w).send Y := by
  have H1 := congrArg (fun p : Law (β × γ) => p.send Prod.fst) h
  have H2 := congrArg (fun p : Law (β × γ) => p.send Prod.snd) h
  simp only [send_send] at H1 H2
  by_cases hh : 0 < P.send W w
  · apply Law.ext; intro x
    have he : P.send W w * (P.after W w).send X x =
        Q.send V w * (Q.after V w).send Y x := by rw [← joint_after, ← joint_after, h]
    rw [← H2] at he
    exact mul_left_cancel₀ hh.ne' he
  · have hh' : ¬ 0 < Q.send V w := by rwa [← H2]
    rw [send_apply] at hh hh'
    simp only [after, condP, dite_eq_right hh, dite_eq_right hh', H1]

/-- Binary mixture; real probability t for the first option.-/
def mixture (P Q : Law α) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Law α :=
  ⟨fun a => t * P a + (1-t) * Q a, fun a => add_nonneg
    (mul_nonneg h0 (P.nonneg a)) (mul_nonneg (by linarith) (Q.nonneg a)), by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Law.total]; ring⟩

/--
@isnad1 id=eq.2h5v.s6.535337b36a11 from=translated src=- shape=bff16e1e vocab=a256affe
-/
lemma mixture_apply (P Q : Law α) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (x : α) :
    mixture P Q t h0 h1 x = t * P x + (1-t)*Q x := rfl

/--
@isnad1 id=eq.2h5v.s6.8f9ad8917c86 from=translated src=- shape=b6cf93ab vocab=d8fbf939
-/
lemma mixture_Ex (P Q : Law α) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (f : α → ℝ) :
    (mixture P Q t h0 h1).Ex f = t * P.Ex f + (1-t) * Q.Ex f := by
  simp_rw [Ex,mixture_apply, add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

/--
@isnad1 id=le.0h3v.s5.09a80efd81d6 from=translated src=- shape=e6563b62 vocab=a76a59b7
-/
lemma le_one (P : Law α) (x : α) : P x ≤ 1 := by
  calc
    P x ≤ ∑ y, P y := Finset.single_le_sum (fun y _ => P.nonneg y) (Finset.mem_univ x)
    _ = 1 := P.total

/-- Change density proportionally to a nonnegative function.-/
def proportional (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (ht : 0 < ∑ x, w x) : Law α :=
  ⟨fun x => w x / ∑ y, w y, fun x => div_nonneg (hw x) ht.le, by rw [← Finset.sum_div, div_self ht.ne']⟩

/--
@isnad1 id=eq.2h3v.s6.d7201b4600a6 from=translated src=- shape=ce032272 vocab=6a3aac21
-/
lemma proportional_apply (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (ht : 0 < ∑ x, w x) (x) :
    proportional w hw ht x = w x / ∑ y, w y := rfl

end Law
end FourierLLogL

end OAI
