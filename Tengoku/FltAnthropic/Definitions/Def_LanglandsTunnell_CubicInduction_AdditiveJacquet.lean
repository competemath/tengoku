import Tengoku.Seed.NumberTheory.NumberField.Completion.FinitePlace
import Tengoku.Seed.RepresentationTheory.Basic
import Tengoku.Seed.Topology.LocallyConstant.Basic
import Tengoku.Seed.Topology.Algebra.Valued.LocallyCompact

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

set_option autoImplicit false

open IsDedekindDomain NumberField

noncomputable section

namespace LanglandsTunnell.CubicInduction

section AdditiveJacquet

variable (v : HeightOneSpectrum (𝓞 ℚ))

def translateFn (y : v.adicCompletion ℚ) : Module.End ℂ (v.adicCompletion ℚ → ℂ) where
  toFun φ := fun x => φ (x + y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/--
@isnad1 id=eq.0h4v.s9.6029e27844dd from=translated src=- shape=9b509918 vocab=aeb1760a
-/
@[simp] theorem translateFn_apply (y : v.adicCompletion ℚ) (φ : v.adicCompletion ℚ → ℂ)
    (x : v.adicCompletion ℚ) : translateFn v y φ x = φ (x + y) := rfl

def translateRep :
    Representation ℂ (Multiplicative (v.adicCompletion ℚ)) (v.adicCompletion ℚ → ℂ) where
  toFun y := translateFn v (Multiplicative.toAdd y)
  map_one' := by
    refine LinearMap.ext fun φ => funext fun x => ?_
    simp
  map_mul' y z := by
    refine LinearMap.ext fun φ => funext fun x => ?_
    simp [add_assoc]

def stepFunctions : Submodule ℂ (v.adicCompletion ℚ → ℂ) where
  carrier := {φ | IsLocallyConstant φ ∧ HasCompactSupport φ}
  add_mem' := fun {φ ψ} hφ hψ => ⟨hφ.1.add hψ.1, hφ.2.add hψ.2⟩
  zero_mem' := ⟨IsLocallyConstant.const 0, by
    rw [HasCompactSupport, tsupport, Function.support_zero, closure_empty]
    exact isCompact_empty⟩
  smul_mem' := by
    intro c φ hφ
    obtain ⟨hlc, hcs⟩ := hφ
    exact ⟨hlc.comp (c * ·), hcs.comp_left (g := (c * ·)) (mul_zero c)⟩

/--
@isnad1 id=iff.0h2v.s8.02ddfa53aa8f from=translated src=- shape=9fdfab0a vocab=c2fe0d20
-/
theorem mem_stepFunctions_iff (φ : v.adicCompletion ℚ → ℂ) :
    φ ∈ stepFunctions v ↔ IsLocallyConstant φ ∧ HasCompactSupport φ := Iff.rfl

/--
@isnad1 id=mem.1h3v.s9.843067f6e565 from=translated src=- shape=139bbd23 vocab=e07481d5
-/
theorem translateFn_mem_stepFunctions (y : v.adicCompletion ℚ) {φ : v.adicCompletion ℚ → ℂ}
    (hφ : φ ∈ stepFunctions v) : translateFn v y φ ∈ stepFunctions v :=
  ⟨hφ.1.comp_continuous (continuous_add_const y), hφ.2.comp_homeomorph (Homeomorph.addRight y)⟩

def translateRepStep :
    Representation ℂ (Multiplicative (v.adicCompletion ℚ)) ↥(stepFunctions v) where
  toFun y := (translateFn v (Multiplicative.toAdd y)).restrict
    fun φ hφ => translateFn_mem_stepFunctions v (Multiplicative.toAdd y) hφ
  map_one' := by
    refine LinearMap.ext fun φ => Subtype.ext (funext fun x => ?_)
    simp [LinearMap.restrict_apply]
  map_mul' y z := by
    refine LinearMap.ext fun φ => Subtype.ext (funext fun x => ?_)
    simp [LinearMap.restrict_apply, add_assoc]

/--
@isnad1 id=eq.0h4v.s13.57a9267df3a9 from=translated src=- shape=0ca06346 vocab=9d39d767
-/
@[simp] theorem translateRepStep_apply_coe (y : Multiplicative (v.adicCompletion ℚ))
    (φ : ↥(stepFunctions v)) (x : v.adicCompletion ℚ) :
    (translateRepStep v y φ : v.adicCompletion ℚ → ℂ) x = (φ : v.adicCompletion ℚ → ℂ)
      (x + Multiplicative.toAdd y) := rfl

def translationKer : Submodule ℂ ↥(stepFunctions v) :=
  Submodule.span ℂ (Set.range fun p : Multiplicative (v.adicCompletion ℚ) × ↥(stepFunctions v) =>
    translateRepStep v p.1 p.2 - p.2)

/--
@isnad1 id=mem.0h3v.s13.51f70a8a48ab from=translated src=- shape=25064b67 vocab=7cd45762
-/
theorem sub_mem_translationKer (y : Multiplicative (v.adicCompletion ℚ)) (φ : ↥(stepFunctions v)) :
    translateRepStep v y φ - φ ∈ translationKer v :=
  Submodule.subset_span ⟨(y, φ), rfl⟩

def ballIndicator (y : v.adicCompletion ℚ) (k : ℤ) : v.adicCompletion ℚ → ℂ :=
  fun x => if Valued.v (x - y) ≤ WithZero.exp (-k) then 1 else 0

/--
@isnad1 id=ex.0h2v.s8.f3145b5860eb from=translated src=- shape=2969a891 vocab=bd4a84bd
-/
theorem exists_valued_eq_exp (n : ℤ) :
    ∃ t : v.adicCompletion ℚ, t ≠ 0 ∧ Valued.v t = WithZero.exp n := by
  obtain ⟨t, ht⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective ℚ v (WithZero.exp n)
  refine ⟨t, ?_, ht⟩
  rintro rfl
  rw [map_zero] at ht
  exact WithZero.exp_ne_zero ht.symm

/--
@isnad1 id=eq.2h4v.s10.2d280ee4d4c3 from=translated src=- shape=4950a8ee vocab=4f8c6a8d
-/
theorem setOf_valued_sub_le_eq_image (y : v.adicCompletion ℚ) {t : v.adicCompletion ℚ} (ht : t ≠ 0)
    {k : ℤ} (htk : Valued.v t = WithZero.exp (-k)) :
    {x : v.adicCompletion ℚ | Valued.v (x - y) ≤ WithZero.exp (-k)} =
      (fun z : v.adicCompletion ℚ => y + t * z) '' {z : v.adicCompletion ℚ | Valued.v z ≤ 1} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro hx
    refine ⟨t⁻¹ * (x - y), ?_, by rw [mul_inv_cancel_left₀ ht, add_sub_cancel]⟩
    rw [map_mul, map_inv₀, htk]
    calc (WithZero.exp (-k))⁻¹ * Valued.v (x - y)
        ≤ (WithZero.exp (-k))⁻¹ * WithZero.exp (-k) := mul_le_mul_right hx _
      _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
  · rintro ⟨z, hz, rfl⟩
    rw [add_sub_cancel_left, map_mul, htk]
    calc WithZero.exp (-k) * Valued.v z ≤ WithZero.exp (-k) * 1 := mul_le_mul_right hz _
      _ = WithZero.exp (-k) := mul_one _

/--
@isnad1 id=ex.0h2v.s10.9c8158e5367e from=translated src=- shape=32174070 vocab=09471d4e
-/
theorem exists_integer_valued_sub_lt_one (x : v.adicCompletionIntegers ℚ) :
    ∃ a : 𝓞 ℚ, Valued.v (algebraMap (𝓞 ℚ) (v.adicCompletion ℚ) a - (x : v.adicCompletion ℚ)) < 1 := by
  have hbridge : ∀ z : ℚ, Valued.v (algebraMap ℚ (v.adicCompletion ℚ) z) = v.valuation ℚ z := fun z =>
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v z
  have hn : {z : v.adicCompletion ℚ | Valued.v (z - (x : v.adicCompletion ℚ)) < 1} ∈
      nhds (x : v.adicCompletion ℚ) := by
    refine Valued.mem_nhds.mpr ⟨1, fun z hz => ?_⟩
    have hz' : Valued.v.restrict (z - (x : v.adicCompletion ℚ)) < 1 := by
      rw [← Units.val_one]; exact hz
    exact (Valuation.restrict_lt_one_iff _).mp hz'
  obtain ⟨_, hz, y, rfl⟩ := mem_closure_iff_nhds.mp
    (HeightOneSpectrum.denseRange_algebraMap (K := ℚ) (v := v) (x : v.adicCompletion ℚ)) _ hn
  have hy1 : Valued.v (algebraMap ℚ (v.adicCompletion ℚ) y - (x : v.adicCompletion ℚ)) < 1 := hz
  have hyint : v.valuation ℚ y ≤ 1 := by
    have hx1 : Valued.v (x : v.adicCompletion ℚ) ≤ 1 := x.2
    have h : Valued.v (algebraMap ℚ (v.adicCompletion ℚ) y) ≤ 1 := by
      have := Valuation.map_add (Valued.v : Valuation (v.adicCompletion ℚ) _)
        (algebraMap ℚ (v.adicCompletion ℚ) y - (x : v.adicCompletion ℚ)) (x : v.adicCompletion ℚ)
      rw [sub_add_cancel] at this
      exact this.trans (max_le hy1.le hx1)
    rwa [hbridge] at h
  obtain ⟨a, ha⟩ := HeightOneSpectrum.exists_valuation_sub_lt_of_integer v hyint 1
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap (𝓞 ℚ) (v.adicCompletion ℚ) a - algebraMap ℚ (v.adicCompletion ℚ) y) < 1 := by
    rw [IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ (v.adicCompletion ℚ) a, ← map_sub, hbridge]
    exact ha.trans_eq Units.val_one
  have := Valuation.map_add (Valued.v : Valuation (v.adicCompletion ℚ) _)
    (algebraMap (𝓞 ℚ) (v.adicCompletion ℚ) a - algebraMap ℚ (v.adicCompletion ℚ) y)
    (algebraMap ℚ (v.adicCompletion ℚ) y - (x : v.adicCompletion ℚ))
  rw [sub_add_sub_cancel] at this
  exact lt_of_le_of_lt this (max_lt ha' hy1)

/--
@isnad1 id=iff.0h2v.s11.2c11bf2d54f3 from=translated src=- shape=2a9f82a8 vocab=627a4150
-/
theorem mem_maximalIdeal_adicCompletionIntegers_iff (d : v.adicCompletionIntegers ℚ) :
    d ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ↔ Valued.v (d : v.adicCompletion ℚ) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  have hd : Valued.v (d : v.adicCompletion ℚ) ≤ 1 := d.2
  exact ⟨fun h => lt_of_le_of_ne hd h, fun h => ne_of_lt h⟩

/--
@isnad1 id=surjecti.0h1v.s12.52fc5190f729 from=translated src=- shape=e711aa1e vocab=71e7cb0b
-/
theorem residue_algebraMap_ringOfIntegers_surjective :
    Function.Surjective (fun a : 𝓞 ℚ => IsLocalRing.residue (v.adicCompletionIntegers ℚ)
      (algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) a)) := by
  intro z
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨a, ha⟩ := exists_integer_valued_sub_lt_one v x
  refine ⟨a, ?_⟩
  show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
  rw [Ideal.Quotient.eq, mem_maximalIdeal_adicCompletionIntegers_iff, AddSubgroupClass.coe_sub]
  exact ha

/--
@isnad1 id=iff.0h2v.s13.a472bb0595a8 from=translated src=- shape=fb2527ab vocab=f28a0f96
-/
theorem residue_algebraMap_ringOfIntegers_eq_zero_iff (a : 𝓞 ℚ) :
    IsLocalRing.residue (v.adicCompletionIntegers ℚ) (algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) a) = 0 ↔
      a ∈ v.asIdeal := by
  rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_adicCompletionIntegers_iff]
  simp only [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_of_algebraMap]
  exact HeightOneSpectrum.intValuation_lt_one_iff_mem v a

/--
@isnad1 id=ex.0h1v.s9.4433c11fd107 from=translated src=- shape=92d4f187 vocab=57e20205
-/
theorem exists_bijective_quotient_residueField :
    ∃ f : 𝓞 ℚ ⧸ v.asIdeal → IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ), Function.Bijective f := by
  refine ⟨Ideal.Quotient.lift v.asIdeal
    ((IsLocalRing.residue (v.adicCompletionIntegers ℚ)).comp (algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ)))
    (fun a ha => (residue_algebraMap_ringOfIntegers_eq_zero_iff v a).mpr ha), ?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.Quotient.lift_mk] at hz
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((residue_algebraMap_ringOfIntegers_eq_zero_iff v a).mp hz)
  · intro z
    obtain ⟨a, ha⟩ := residue_algebraMap_ringOfIntegers_surjective v z
    exact ⟨Ideal.Quotient.mk _ a, by rw [Ideal.Quotient.lift_mk]; exact ha⟩

/--
@isnad1 id=eq.0h1v.s8.6912d486a851 from=translated src=- shape=176cc9ca vocab=8ef11997
-/
theorem natCard_residueField_adicCompletionIntegers :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = Nat.card (𝓞 ℚ ⧸ v.asIdeal) := by
  obtain ⟨f, hf⟩ := exists_bijective_quotient_residueField v
  exact (Nat.card_eq_of_bijective f hf).symm

/--
@isnad1 id=isclopen.0h3v.s9.84bbc2fd1385 from=translated src=- shape=2fe751e0 vocab=1d9af6cd
-/
theorem isClopen_setOf_valued_sub_le (y : v.adicCompletion ℚ) (k : ℤ) :
    IsClopen {x : v.adicCompletion ℚ | Valued.v (x - y) ≤ WithZero.exp (-k)} := by
  obtain ⟨t, ht, htk⟩ := exists_valued_eq_exp v (-k)
  have hpre : {x : v.adicCompletion ℚ | Valued.v (x - y) ≤ WithZero.exp (-k)} =
      (fun x : v.adicCompletion ℚ => t⁻¹ * (x - y)) ⁻¹' {z : v.adicCompletion ℚ | Valued.v z ≤ 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, map_mul, map_inv₀, htk]
    constructor
    · intro hx
      calc (WithZero.exp (-k))⁻¹ * Valued.v (x - y)
          ≤ (WithZero.exp (-k))⁻¹ * WithZero.exp (-k) := mul_le_mul_right hx _
        _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
    · intro hx
      have h := mul_le_mul_right hx (WithZero.exp (-k))
      rwa [← mul_assoc, mul_inv_cancel₀ WithZero.exp_ne_zero, one_mul, mul_one] at h
  rw [hpre]
  exact (Valued.isClopen_integer (v.adicCompletion ℚ)).preimage
    (continuous_const.mul (continuous_id.sub continuous_const))

/--
@isnad1 id=ex.0h2v.s8.260cc05a50e5 from=translated src=- shape=37a066fd vocab=66f098f3
-/
theorem exists_valued_le_exp (x : v.adicCompletion ℚ) : ∃ n : ℕ, Valued.v x ≤ WithZero.exp (n : ℤ) := by
  by_cases h0 : Valued.v x = 0
  · exact ⟨0, by rw [h0]; exact zero_le⟩
  · obtain ⟨L, hL⟩ : ∃ L : ℤ, Valued.v x = WithZero.exp L := ⟨_, (WithZero.exp_log h0).symm⟩
    refine ⟨L.toNat, ?_⟩
    rw [hL, WithZero.exp_le_exp]
    exact Int.self_le_toNat L

/--
@isnad1 id=iff.0h1v.s6.10cf4d3ca601 from=translated src=- shape=f06347ab vocab=6b2015c6
-/
theorem withZero_lt_one_iff_le_exp_neg_one (e : WithZero (Multiplicative ℤ)) : e < 1 ↔ e ≤ WithZero.exp (-1) := by
  rcases eq_or_ne e 0 with rfl | he
  · exact iff_of_true (pos_iff_ne_zero.mpr one_ne_zero) zero_le
  · obtain ⟨n, rfl⟩ : ∃ n : ℤ, e = WithZero.exp n := ⟨_, (WithZero.exp_log he).symm⟩
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp, WithZero.exp_le_exp]
    omega

/--
@isnad1 id=iff.1h5v.s10.e1af80e9f12d from=translated src=- shape=cf324a9c vocab=51916371
-/
theorem valued_mul_le_exp_iff {t : v.adicCompletion ℚ} {a : ℤ} (hta : Valued.v t = WithZero.exp (-a))
    (z : v.adicCompletion ℚ) (j : ℤ) :
    Valued.v (t * z) ≤ WithZero.exp (-(j + a)) ↔ Valued.v z ≤ WithZero.exp (-j) := by
  rw [map_mul, hta, show -(j + a) = -a + -j by ring, WithZero.exp_add]
  constructor
  · intro h
    have h' := mul_le_mul_right h (WithZero.exp (-a))⁻¹
    rwa [inv_mul_cancel_left₀ WithZero.exp_ne_zero, inv_mul_cancel_left₀ WithZero.exp_ne_zero] at h'
  · intro h
    exact mul_le_mul_right h _

/--
@isnad1 id=ex.6h8v.s11.14975c6deba3 from=translated src=- shape=0d809695 vocab=28330b01
-/
theorem exists_ball_representatives_of_valued_eq {k m : ℤ} {X : Finset (v.adicCompletion ℚ)}
    (hX : ∀ r ∈ X, Valued.v r ≤ WithZero.exp (-k))
    (hX' : ∀ x : v.adicCompletion ℚ, Valued.v x ≤ WithZero.exp (-k) →
      ∃! r, r ∈ X ∧ Valued.v (x - r) ≤ WithZero.exp (-m))
    {t : v.adicCompletion ℚ} (ht : t ≠ 0) {a : ℤ} (hta : Valued.v t = WithZero.exp (-a))
    {k' m' : ℤ} (hk' : k' = k + a) (hm' : m' = m + a) :
    ∃ Y : Finset (v.adicCompletion ℚ), (∀ r ∈ Y, Valued.v r ≤ WithZero.exp (-k')) ∧
      (∀ x : v.adicCompletion ℚ, Valued.v x ≤ WithZero.exp (-k') →
        ∃! r, r ∈ Y ∧ Valued.v (x - r) ≤ WithZero.exp (-m')) ∧
      Y.card = X.card := by
  classical
  subst hk' hm'
  refine ⟨X.image (t * ·), ?_, ?_, Finset.card_image_of_injective _ (mul_right_injective₀ ht)⟩
  · intro r hr
    obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.mp hr
    exact (valued_mul_le_exp_iff v hta r₀ k).mpr (hX r₀ hr₀)
  · intro x hx
    have hx' : Valued.v (t⁻¹ * x) ≤ WithZero.exp (-k) := by
      rw [← valued_mul_le_exp_iff v hta, mul_inv_cancel_left₀ ht]
      exact hx
    obtain ⟨r₀, ⟨hr₀, hxr₀⟩, huniq⟩ := hX' (t⁻¹ * x) hx'
    refine ⟨t * r₀, ⟨Finset.mem_image_of_mem _ hr₀, ?_⟩, ?_⟩
    · have e : x - t * r₀ = t * (t⁻¹ * x - r₀) := by rw [mul_sub, mul_inv_cancel_left₀ ht]
      rw [e]
      exact (valued_mul_le_exp_iff v hta _ m).mpr hxr₀
    · rintro r ⟨hr, hclose⟩
      obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hr
      have e : x - t * r₁ = t * (t⁻¹ * x - r₁) := by rw [mul_sub, mul_inv_cancel_left₀ ht]
      rw [e, valued_mul_le_exp_iff v hta] at hclose
      rw [huniq r₁ ⟨hr₁, hclose⟩]

/--
@isnad1 id=ex.5h5v.s12.657c55673862 from=translated src=- shape=30000024 vocab=adb1b7d0
-/
theorem exists_ball_representatives_add {k n : ℤ} (hkn : k ≤ n) {X Y : Finset (v.adicCompletion ℚ)}
    (hX : ∀ r ∈ X, Valued.v r ≤ WithZero.exp (-k))
    (hX' : ∀ x : v.adicCompletion ℚ, Valued.v x ≤ WithZero.exp (-k) →
      ∃! r, r ∈ X ∧ Valued.v (x - r) ≤ WithZero.exp (-n))
    (hY : ∀ s ∈ Y, Valued.v s ≤ WithZero.exp (-n))
    (hY' : ∀ x : v.adicCompletion ℚ, Valued.v x ≤ WithZero.exp (-n) →
      ∃! s, s ∈ Y ∧ Valued.v (x - s) ≤ WithZero.exp (-(n + 1))) :
    ∃ Z : Finset (v.adicCompletion ℚ), (∀ z ∈ Z, Valued.v z ≤ WithZero.exp (-k)) ∧
      (∀ x : v.adicCompletion ℚ, Valued.v x ≤ WithZero.exp (-k) →
        ∃! z, z ∈ Z ∧ Valued.v (x - z) ≤ WithZero.exp (-(n + 1))) ∧
      Z.card = X.card * Y.card ∧
      ∀ ψ : v.adicCompletion ℚ → ℂ, ∑ z ∈ Z, ψ z = ∑ r ∈ X, ∑ s ∈ Y, ψ (r + s) := by
  classical
  have hn1 : WithZero.exp (-(n + 1)) ≤ WithZero.exp (-n) := WithZero.exp_le_exp.mpr (by omega)
  have hn0 : WithZero.exp (-n) ≤ WithZero.exp (-k) := WithZero.exp_le_exp.mpr (by omega)

  have hdecomp : ∀ x : v.adicCompletion ℚ, Valued.v x ≤ WithZero.exp (-k) →
      ∃! p : v.adicCompletion ℚ × v.adicCompletion ℚ, p ∈ X ×ˢ Y ∧
        Valued.v (x - (p.1 + p.2)) ≤ WithZero.exp (-(n + 1)) := by
    intro x hx
    obtain ⟨r, ⟨hr, hxr⟩, hruniq⟩ := hX' x hx
    obtain ⟨s, ⟨hs, hxs⟩, hsuniq⟩ := hY' (x - r) hxr
    refine ⟨(r, s), ⟨Finset.mem_product.mpr ⟨hr, hs⟩, ?_⟩, ?_⟩
    · show Valued.v (x - (r + s)) ≤ WithZero.exp (-(n + 1))
      rw [← sub_sub]
      exact hxs
    rintro ⟨r', s'⟩ ⟨hp, hclose⟩
    replace hclose : Valued.v (x - (r' + s')) ≤ WithZero.exp (-(n + 1)) := hclose
    obtain ⟨hr', hs'⟩ := Finset.mem_product.mp hp
    have hxr' : Valued.v (x - r') ≤ WithZero.exp (-n) := by
      have e : x - r' = (x - (r' + s')) + s' := by ring
      rw [e]
      exact (Valuation.map_add _ _ _).trans (max_le (hclose.trans hn1) (hY s' hs'))
    obtain rfl : r' = r := hruniq r' ⟨hr', hxr'⟩
    have hss : s' = s := hsuniq s' ⟨hs', by rw [sub_sub]; exact hclose⟩
    rw [hss]
  have hsum : ∀ p ∈ X ×ˢ Y, Valued.v (Prod.fst p + Prod.snd p) ≤ WithZero.exp (-k) := by
    intro p hp
    obtain ⟨hr, hs⟩ := Finset.mem_product.mp hp
    exact (Valuation.map_add _ _ _).trans (max_le (hX _ hr) ((hY _ hs).trans hn0))
  have hinj : Set.InjOn (fun p : v.adicCompletion ℚ × v.adicCompletion ℚ => p.1 + p.2)
      (((X ×ˢ Y : Finset (v.adicCompletion ℚ × v.adicCompletion ℚ)) :
        Set (v.adicCompletion ℚ × v.adicCompletion ℚ))) := by
    intro p hp p' hp' hpp'
    have hpp'' : p.1 + p.2 = p'.1 + p'.2 := hpp'
    obtain ⟨q, -, hquniq⟩ := hdecomp (p.1 + p.2) (hsum p hp)
    have h1 : p = q := hquniq p ⟨hp, by rw [sub_self, map_zero]; exact zero_le⟩
    have h2 : p' = q := hquniq p' ⟨hp', by rw [hpp'', sub_self, map_zero]; exact zero_le⟩
    rw [h1, h2]
  refine ⟨(X ×ˢ Y).image fun p => p.1 + p.2, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    exact hsum p hp
  · intro x hx
    obtain ⟨p, ⟨hp, hxp⟩, hpuniq⟩ := hdecomp x hx
    refine ⟨p.1 + p.2, ⟨Finset.mem_image_of_mem _ hp, hxp⟩, ?_⟩
    rintro z ⟨hz, hxz⟩
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hz
    rw [hpuniq p' ⟨hp', hxz⟩]
  · rw [Finset.card_image_of_injOn hinj, Finset.card_product]
  · intro ψ
    rw [Finset.sum_image hinj, Finset.sum_product]

/--
@isnad1 id=eq.0h4v.s9.2801ecf4ade6 from=translated src=- shape=64515eda vocab=54210fec
-/
theorem translateFn_ballIndicator (c y : v.adicCompletion ℚ) (k : ℤ) :
    translateFn v c (ballIndicator v y k) = ballIndicator v (y - c) k := by
  funext x
  simp only [translateFn_apply, ballIndicator]
  rw [show x + c - y = x - (y - c) by ring]

/--
@isnad1 id=eq.3h5v.s10.9255d2cd9661 from=translated src=- shape=369b9637 vocab=3b5bede6
-/
theorem ballIndicator_eq_sum_ballIndicator (y : v.adicCompletion ℚ) {k m : ℤ} (hkm : k ≤ m)
    {X : Finset (v.adicCompletion ℚ)} (hX : ∀ r ∈ X, Valued.v r ≤ WithZero.exp (-k))
    (hX' : ∀ x : v.adicCompletion ℚ, Valued.v x ≤ WithZero.exp (-k) →
      ∃! r, r ∈ X ∧ Valued.v (x - r) ≤ WithZero.exp (-m)) :
    ballIndicator v y k = ∑ r ∈ X, ballIndicator v (y + r) m := by
  have hmk : WithZero.exp (-m) ≤ WithZero.exp (-k) := WithZero.exp_le_exp.mpr (by omega)
  funext x
  rw [Finset.sum_apply]
  simp only [ballIndicator]
  by_cases hx : Valued.v (x - y) ≤ WithZero.exp (-k)
  · rw [ite_eq_left hx]
    obtain ⟨r₀, ⟨hr₀, hxr₀⟩, huniq⟩ := hX' (x - y) hx
    rw [Finset.sum_eq_single_of_mem r₀ hr₀]
    · rw [ite_eq_left]
      rw [show x - (y + r₀) = x - y - r₀ by ring]
      exact hxr₀
    · intro r hr hne
      rw [ite_eq_right]
      intro h
      apply hne
      refine huniq r ⟨hr, ?_⟩
      rw [show x - y - r = x - (y + r) by ring]
      exact h
  · rw [ite_eq_right hx]
    symm
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [ite_eq_right]
    intro h
    apply hx
    rw [show x - y = (x - (y + r)) + r by ring]
    exact (Valuation.map_add _ _ _).trans (max_le (h.trans hmk) (hX r hr))

/--
@isnad1 id=eq.2h6v.s11.327096c920ae from=translated src=- shape=e8821cc6 vocab=29fcee14
-/
theorem sum_ite_valued_sub_le {k m : ℤ} {X : Finset (v.adicCompletion ℚ)}
    (hX' : ∀ x : v.adicCompletion ℚ, Valued.v x ≤ WithZero.exp (-k) →
      ∃! r, r ∈ X ∧ Valued.v (x - r) ≤ WithZero.exp (-m))
    {x : v.adicCompletion ℚ} (hx : Valued.v x ≤ WithZero.exp (-k)) (c : ℂ) :
    (∑ r ∈ X, if Valued.v (x - r) ≤ WithZero.exp (-m) then c else 0) = c := by
  obtain ⟨r₀, ⟨hr₀, hxr₀⟩, huniq⟩ := hX' x hx
  rw [Finset.sum_eq_single_of_mem r₀ hr₀, ite_eq_left hxr₀]
  intro r hr hne
  exact ite_eq_right fun h => hne (huniq r ⟨hr, h⟩)

/--
@isnad1 id=eq.5h6v.s11.2fd337f64876 from=translated src=- shape=c37587b4 vocab=f5c8a7ca
-/
theorem sum_eq_sum_of_ball_representatives {φ : v.adicCompletion ℚ → ℂ} {k m : ℤ}
    (hconst : ∀ x y, Valued.v (x - y) ≤ WithZero.exp (-m) → φ x = φ y)
    {X : Finset (v.adicCompletion ℚ)} (hX : ∀ r ∈ X, Valued.v r ≤ WithZero.exp (-k))
    (hX' : ∀ x : v.adicCompletion ℚ, Valued.v x ≤ WithZero.exp (-k) →
      ∃! r, r ∈ X ∧ Valued.v (x - r) ≤ WithZero.exp (-m))
    {X' : Finset (v.adicCompletion ℚ)} (hY : ∀ r ∈ X', Valued.v r ≤ WithZero.exp (-k))
    (hY' : ∀ x : v.adicCompletion ℚ, Valued.v x ≤ WithZero.exp (-k) →
      ∃! r, r ∈ X' ∧ Valued.v (x - r) ≤ WithZero.exp (-m)) :
    ∑ r ∈ X, φ r = ∑ r ∈ X', φ r :=
  calc ∑ r ∈ X, φ r
      = ∑ r ∈ X, ∑ r' ∈ X', (if Valued.v (r - r') ≤ WithZero.exp (-m) then φ r' else 0) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        obtain ⟨r', ⟨hr', hrr'⟩, huniq⟩ := hY' r (hX r hr)
        rw [Finset.sum_eq_single_of_mem r' hr', ite_eq_left hrr']
        · exact hconst r r' hrr'
        · intro s hs hne
          exact ite_eq_right fun h => hne (huniq s ⟨hs, h⟩)
    _ = ∑ r' ∈ X', ∑ r ∈ X, (if Valued.v (r - r') ≤ WithZero.exp (-m) then φ r' else 0) :=
        Finset.sum_comm
    _ = ∑ r' ∈ X', φ r' := by
        refine Finset.sum_congr rfl fun r' hr' => ?_
        refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) (sum_ite_valued_sub_le v hX' (hY r' hr') (φ r'))
        rw [Valuation.map_sub_swap]

/--
@isnad1 id=eq.7h7v.s11.dc088a684dd9 from=translated src=- shape=b18c831a vocab=f5c8a7ca
-/
theorem sum_eq_sum_of_ball_representatives_of_le {φ : v.adicCompletion ℚ → ℂ} {k k' m : ℤ}
    (hk'k : k' ≤ k) (hkm : k ≤ m) (hsupp : ∀ x, φ x ≠ 0 → Valued.v x ≤ WithZero.exp (-k))
    (hconst : ∀ x y, Valued.v (x - y) ≤ WithZero.exp (-m) → φ x = φ y)
    {X : Finset (v.adicCompletion ℚ)} (hX : ∀ r ∈ X, Valued.v r ≤ WithZero.exp (-k))
    (hX' : ∀ x : v.adicCompletion ℚ, Valued.v x ≤ WithZero.exp (-k) →
      ∃! r, r ∈ X ∧ Valued.v (x - r) ≤ WithZero.exp (-m))
    {X' : Finset (v.adicCompletion ℚ)}
    (hY' : ∀ x : v.adicCompletion ℚ, Valued.v x ≤ WithZero.exp (-k') →
      ∃! r, r ∈ X' ∧ Valued.v (x - r) ≤ WithZero.exp (-m)) :
    ∑ r ∈ X', φ r = ∑ r ∈ X, φ r := by
  have hkk' : WithZero.exp (-k) ≤ WithZero.exp (-k') := WithZero.exp_le_exp.mpr (by omega)
  have hmk : WithZero.exp (-m) ≤ WithZero.exp (-k) := WithZero.exp_le_exp.mpr (by omega)
  rw [← Finset.sum_filter_of_ne (s := X') (p := fun r => Valued.v r ≤ WithZero.exp (-k))
    fun r _ hr => hsupp r hr]
  refine sum_eq_sum_of_ball_representatives v hconst (fun r hr => (Finset.mem_filter.mp hr).2) ?_ hX hX'
  intro x hx
  obtain ⟨r, ⟨hr, hxr⟩, huniq⟩ := hY' x (hx.trans hkk')
  have hrk : Valued.v r ≤ WithZero.exp (-k) := by
    rw [show r = x - (x - r) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hx (hxr.trans hmk))
  exact ⟨r, ⟨Finset.mem_filter.mpr ⟨hr, hrk⟩, hxr⟩,
    fun r' hr' => huniq r' ⟨(Finset.mem_filter.mp hr'.1).1, hr'.2⟩⟩

/--
@isnad1 id=mem.2h3v.s9.22fce2718b42 from=translated src=- shape=8892cb7d vocab=83bd05fc
-/
theorem comp_mul_left_mem_stepFunctions {t : v.adicCompletion ℚ} (ht : t ≠ 0)
    {φ : v.adicCompletion ℚ → ℂ} (hφ : φ ∈ stepFunctions v) :
    (fun x => φ (t * x)) ∈ stepFunctions v := by
  obtain ⟨hlc, hcs⟩ := (mem_stepFunctions_iff v φ).mp hφ
  exact (mem_stepFunctions_iff v _).mpr
    ⟨hlc.comp_continuous (continuous_const_mul t), hcs.comp_homeomorph (Homeomorph.mulLeft₀ t ht)⟩

/--
@isnad1 id=eq.2h5v.s9.b7ae2cc5c866 from=translated src=- shape=bf50202d vocab=7e5d1604
-/
theorem ballIndicator_comp_mul_left {t : v.adicCompletion ℚ} (ht : t ≠ 0) {a : ℤ}
    (hta : Valued.v t = WithZero.exp (-a)) (y : v.adicCompletion ℚ) (k : ℤ) :
    (fun x => ballIndicator v y k (t * x)) = ballIndicator v (t⁻¹ * y) (k - a) := by
  funext x
  have hiff : Valued.v (t * x - y) ≤ WithZero.exp (-k) ↔
      Valued.v (x - t⁻¹ * y) ≤ WithZero.exp (-(k - a)) := by
    rw [show t * x - y = t * (x - t⁻¹ * y) by rw [mul_sub, mul_inv_cancel_left₀ ht]]
    have h := valued_mul_le_exp_iff v hta (x - t⁻¹ * y) (k - a)
    rwa [sub_add_cancel] at h
  by_cases h : Valued.v (t * x - y) ≤ WithZero.exp (-k)
  · simp only [ballIndicator, ite_eq_left h, ite_eq_left (hiff.mp h)]
  · simp only [ballIndicator, ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

end AdditiveJacquet

end LanglandsTunnell.CubicInduction

end
