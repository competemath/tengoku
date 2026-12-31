import Tengoku.OpenaiMath.OAI.Geometry.Zonotope.Halfspaces

namespace OAI

noncomputable section
open Set
open scoped BigOperators

namespace DiagonalZonotope
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/--
@isnad1 id=eq.0h3v.s7.bc6c2cc911d5 from=translated src=- shape=e9a14f3c vocab=9db5e453
-/
lemma support_value_smul (u : ι → ℝ) (c : ℝ) :
    ((∑ i, |(c • u) i|) + |∑ i, (c • u) i|) / 2 =
      |c| * (((∑ i, |u i|) + |∑ i, u i|) / 2) := by
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
  rw [← mul_add, mul_div_assoc]

end DiagonalZonotope

end

end OAI
