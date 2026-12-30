import Tengoku

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/
namespace Tengoku.FltAnthropic end Tengoku.FltAnthropic open Tengoku.FltAnthropic
set_option autoImplicit false

/--
@isnad1 id=isalgebr.0h0v.s4.92f995461263 from=translated src=- shape=3905abf2 vocab=c7f7e443
-/
local instance _root_.Tengoku.FltAnthropic.isAlgebraicQbar_cc : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) :=
  AlgebraicClosure.isAlgebraic ℚ
/--
@isnad1 id=isalgclo.0h0v.s4.728a7497b292 from=translated src=- shape=3905abf2 vocab=19b3a995
-/
local instance _root_.Tengoku.FltAnthropic.isAlgClosureQbar_cc : IsAlgClosure ℚ (AlgebraicClosure ℚ) :=
  ⟨inferInstance, inferInstance⟩
/--
@isnad1 id=normal.0h0v.s4.8393bcded6c9 from=translated src=- shape=3905abf2 vocab=399da0a7
-/
local instance _root_.Tengoku.FltAnthropic.normalQbar_cc : Normal ℚ (AlgebraicClosure ℚ) :=
  IsAlgClosure.normal ℚ (AlgebraicClosure ℚ)
noncomputable local instance _root_.Tengoku.FltAnthropic.instDecEqQbar_cc : DecidableEq (AlgebraicClosure ℚ) :=
  Classical.decEq _

noncomputable def _root_.Tengoku.FltAnthropic.complexEmbedding : AlgebraicClosure ℚ →ₐ[ℚ] ℂ :=
  IsAlgClosed.lift

noncomputable local instance _root_.Tengoku.FltAnthropic.instAlgebraQbarComplex : Algebra (AlgebraicClosure ℚ) ℂ :=
  complexEmbedding.toRingHom.toAlgebra
/--
@isnad1 id=isscalar.0h0v.s5.251bfab038d7 from=translated src=- shape=1bdc2383 vocab=ac844c95
-/
local instance _root_.Tengoku.FltAnthropic.instTowerQbarComplex : IsScalarTower ℚ (AlgebraicClosure ℚ) ℂ :=
  IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)

noncomputable def _root_.Tengoku.FltAnthropic.complexConjAlgEquiv : ℂ ≃ₐ[ℚ] ℂ :=
  AlgEquiv.ofCommutes (starRingAut) fun x => map_ratCast (starRingEnd ℂ) x

/--
@isnad1 id=eq.0h1v.s7.d797dbda923d from=translated src=- shape=e23240ae vocab=f1cc4622
-/
@[simp] lemma _root_.Tengoku.FltAnthropic.complexConjAlgEquiv_apply (z : ℂ) : complexConjAlgEquiv z = starRingEnd ℂ z := rfl

/--
@isnad1 id=eq.0h0v.s9.44b00fd2fae5 from=translated src=- shape=4d8ef88e vocab=7caaf643
-/
lemma _root_.Tengoku.FltAnthropic.complexConjAlgEquiv_mul_self : complexConjAlgEquiv * complexConjAlgEquiv = 1 :=
  AlgEquiv.ext fun z => Complex.conj_conj z

noncomputable def _root_.Tengoku.FltAnthropic.complexConjugation : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ :=
  AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := ℂ) (AlgebraicClosure ℚ) complexConjAlgEquiv

/--
@isnad1 id=eq.0h0v.s11.6e04d433481d from=translated src=- shape=28d506fc vocab=296d3cf3
-/
theorem _root_.Tengoku.FltAnthropic.complexConjugation_mul_self : complexConjugation * complexConjugation = 1 := by
  rw [complexConjugation, ← map_mul, complexConjAlgEquiv_mul_self, map_one]

/--
@isnad1 id=eq.0h0v.s10.2ddeb3edb6bf from=translated src=- shape=84d5b544 vocab=a164c2b4
-/
theorem _root_.Tengoku.FltAnthropic.complexConjugation_sq : complexConjugation ^ 2 = 1 := by
  rw [sq]; exact complexConjugation_mul_self

/--
@isnad1 id=eq.0h0v.s9.0b8a28757d41 from=translated src=- shape=43ca4396 vocab=435ec3f0
-/
theorem _root_.Tengoku.FltAnthropic.complexConjugation_inv : complexConjugation⁻¹ = complexConjugation :=
  inv_eq_of_mul_eq_one_right complexConjugation_mul_self

namespace ExtCitation

noncomputable def archimedeanDecomposition :
    Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
  Subgroup.zpowers complexConjugation

noncomputable def archimedeanGen : archimedeanDecomposition :=
  ⟨complexConjugation, Subgroup.mem_zpowers complexConjugation⟩

noncomputable def archimedeanLoc :
    archimedeanDecomposition →* (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
  archimedeanDecomposition.subtype

/--
@isnad1 id=eq.0h0v.s13.80d8e501ddbe from=translated src=- shape=0eacc5c8 vocab=f47c2ef3
-/
@[simp] lemma archimedeanLoc_archimedeanGen :
    archimedeanLoc archimedeanGen = complexConjugation := rfl

end ExtCitation
-- Tengoku: root names of this library moved to Tengoku.FltAnthropic so they do not collide with other libraries (generated)
