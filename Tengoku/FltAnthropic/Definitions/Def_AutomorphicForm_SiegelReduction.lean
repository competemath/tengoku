import Tengoku.FltAnthropic.Definitions.Def_AutomorphicForm_SiegelCoordinates

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

open NumberField IsDedekindDomain Matrix

noncomputable section

namespace AutomorphicForm

namespace SiegelReduction

open AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCoordinates NumberField.AdelicLevel
  NumberField.InfinitePlace

variable (F : Type) [Field F] [NumberField F]

/--
@isnad1 id=eq.0h4v.s11.b6b21b9dcc5e from=translated src=- shape=b4ff59a4 vocab=0247b599
-/
theorem glFin_globalPoints_apply (γ : GL (Fin 2) F) (i j : Fin 2) :
    ((glFin (𝓞 F) F (globalPoints (𝓞 F) F γ) : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)) :
        Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F)) i j
      = algebraMap F (FiniteAdeleRing (𝓞 F) F) ((γ : Matrix (Fin 2) (Fin 2) F) i j) := rfl

/--
@isnad1 id=mem.1h2v.s8.b630ffdf2ca5 from=translated src=- shape=2255861e vocab=dc98aee5
-/
theorem mem_range_of_coe_mem_integralFiniteAdeles {x : F}
    (hx : algebraMap F (FiniteAdeleRing (𝓞 F) F) x ∈ integralFiniteAdeles (𝓞 F) F) :
    x ∈ (algebraMap (𝓞 F) F).range := by
  refine HeightOneSpectrum.mem_integers_of_valuation_le_one F x fun v => ?_
  rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact valued_apply_le_one hx v

/--
@isnad1 id=and.1h4v.s11.731d9a94e36f from=translated src=- shape=4e1ef516 vocab=82ac00cd
-/
theorem mem_range_of_glFin_globalPoints_mem {γ : GL (Fin 2) F}
    (hγ : glFin (𝓞 F) F (globalPoints (𝓞 F) F γ) ∈ finiteIntegralGL2 (𝓞 F) F) (i j : Fin 2) :
    (γ : Matrix (Fin 2) (Fin 2) F) i j ∈ (algebraMap (𝓞 F) F).range ∧
      ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j ∈ (algebraMap (𝓞 F) F).range := by
  rw [mem_finiteIntegralGL2_iff] at hγ
  refine ⟨mem_range_of_coe_mem_integralFiniteAdeles F ?_,
    mem_range_of_coe_mem_integralFiniteAdeles F ?_⟩
  · rw [← glFin_globalPoints_apply]
    exact hγ.1 i j
  · rw [← glFin_globalPoints_apply, map_inv, map_inv]
    exact hγ.2 i j

/--
@isnad1 id=eq.3h2v.s8.89464ad14bfa from=translated src=- shape=1277097f vocab=63e327d9
-/
theorem abs_norm_eq_one_of_mem_range {x : F} (hx : x ∈ (algebraMap (𝓞 F) F).range)
    (hx' : x⁻¹ ∈ (algebraMap (𝓞 F) F).range) (hx0 : x ≠ 0) : |Algebra.norm ℚ x| = 1 := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, hb⟩ := hx'
  have hab : a * b = 1 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [map_mul, map_one, hb, mul_inv_cancel₀ hx0]
  have hu : IsUnit a := IsUnit.of_mul_eq_one b hab
  have h1 := NumberField.isUnit_iff_norm.mp hu
  rw [NumberField.RingOfIntegers.coe_norm] at h1
  exact h1

/--
@isnad1 id=le.2h2v.s7.95aa603c3722 from=translated src=- shape=bfd0b91e vocab=ed9e24eb
-/
theorem one_le_abs_norm_of_mem_range {x : F} (hx : x ∈ (algebraMap (𝓞 F) F).range) (hx0 : x ≠ 0) :
    (1 : ℝ) ≤ |(Algebra.norm ℚ x : ℝ)| := by
  obtain ⟨a, rfl⟩ := hx
  have ha : a ≠ 0 := fun h => hx0 (by rw [h, map_zero])
  have hz : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have hq : (Algebra.norm ℚ (algebraMap (𝓞 F) F a) : ℝ) = ((Algebra.norm ℤ a : ℤ) : ℝ) := by
    rw [show (algebraMap (𝓞 F) F a) = ((a : 𝓞 F) : F) from rfl, ← Algebra.coe_norm_int]
    push_cast
    rfl
  rw [hq, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hz

end SiegelReduction

end AutomorphicForm
