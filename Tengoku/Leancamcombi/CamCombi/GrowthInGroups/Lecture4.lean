module

public import Tengoku.Leancamcombi.CamCombi.Mathlib.Combinatorics.Additive.ApproximateSubgroup
public import Tengoku.Leancamcombi.CamCombi.Util
public import Tengoku

public section

open Group
open scoped Finset MatrixGroups Pointwise

namespace GrowthInGroups.Lecture3
variable {n : Type*} [Fintype n] [DecidableEq n] {K C₀ C : ℝ}

attribute [local instance] Matrix.linftyOpNormedRing

/--
@isnad1 id=le.0h3v.s9.486e664cc36d from=translated src=- shape=f3d2a347 vocab=9c0d25d3
-/
lemma fact_4_1 (S T : GL n ℂ) :
    ‖(S * T * S⁻¹ * T⁻¹ - 1 : Matrix n n ℂ)‖ ≤
      2 * ‖(S⁻¹ : Matrix n n ℂ)‖ * ‖(T⁻¹ : Matrix n n ℂ)‖ *
        ‖(S - 1 : Matrix n n ℂ)‖ * ‖(T - 1 : Matrix n n ℂ)‖ := by
  simpa using norm_commutator_units_sub_one_le S T

end GrowthInGroups.Lecture3
-- Tengoku: 1 registration(s) of this module made local so they do not change other libraries (generated)
