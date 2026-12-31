import Tengoku

namespace OAI

/-!
# The determinant-preserving change in §2

These identities are valid in every commutative ring.  The parameter `t` gives
`(I - 2t n eᵀ) M`, and composition adds parameters.  No division by two is
needed in the coordinate formulas.
-/

namespace StableCoordinate.MatrixChange

variable {K : Type*} [CommRing K]

/-- The negative determinant of the displayed two-by-two matrix.-/
def quad (p s u F : K) : K := s ^ 2 - u ^ 2 + p * F

def pChange (t p s u F J : K) : K :=
  p + 2 * t * quad p s u F * (quad p s u F * (s - u) + p * J)

def sChange (t p s u F J : K) : K :=
  s + t * (2 * J * quad p s u F * u - p * J ^ 2 - (quad p s u F) ^ 2 * F)

def uChange (t p s u F J : K) : K :=
  u + t * (2 * s * J * quad p s u F + p * J ^ 2 - (quad p s u F) ^ 2 * F)

def FChange (t p s u F J : K) : K :=
  F + 2 * t * J * (J * (s + u) - quad p s u F * F)

/-- The defining equation of the five-variable hypersurface.-/
def relation (p s u F J : K) : K :=
  (quad p s u F) ^ 2 * F - (1 + 2 * s * quad p s u F) * J - p * J ^ 2 - u

section Maps
variable {L : Type*} [CommRing L] {G : Type*} [FunLike G K L] [RingHomClass G K L]

/--
@isnad1 id=eq.0h8v.s6.246fbe38a76a from=translated src=- shape=4f92d913 vocab=16b58b79
-/
@[simp] lemma map_quad (h : G) (p s u F : K) :
    h (quad p s u F) = quad (h p) (h s) (h u) (h F) := by
  simp [quad]

/--
@isnad1 id=eq.0h10v.s6.f068b6508cf9 from=translated src=- shape=4c43f0ec vocab=e26ad0b4
-/
@[simp] lemma map_pChange (h : G) (t p s u F J : K) :
    h (pChange t p s u F J) = pChange (h t) (h p) (h s) (h u) (h F) (h J) := by
  simp [pChange, map_ofNat]

/--
@isnad1 id=eq.0h10v.s6.c6818f733712 from=translated src=- shape=4c43f0ec vocab=400d5110
-/
@[simp] lemma map_sChange (h : G) (t p s u F J : K) :
    h (sChange t p s u F J) = sChange (h t) (h p) (h s) (h u) (h F) (h J) := by
  simp [sChange, map_ofNat]

/--
@isnad1 id=eq.0h10v.s6.1d8a4318c518 from=translated src=- shape=4c43f0ec vocab=9648dd70
-/
@[simp] lemma map_uChange (h : G) (t p s u F J : K) :
    h (uChange t p s u F J) = uChange (h t) (h p) (h s) (h u) (h F) (h J) := by
  simp [uChange, map_ofNat]

/--
@isnad1 id=eq.0h10v.s6.98b218ad507f from=translated src=- shape=4c43f0ec vocab=84a197f8
-/
@[simp] lemma map_FChange (h : G) (t p s u F J : K) :
    h (FChange t p s u F J) = FChange (h t) (h p) (h s) (h u) (h F) (h J) := by
  simp [FChange, map_ofNat]

/--
@isnad1 id=eq.0h9v.s6.685f3d7396a5 from=translated src=- shape=7cfecd21 vocab=98f1c7a5
-/
@[simp] lemma map_relation (h : G) (p s u F J : K) :
    h (relation p s u F J) = relation (h p) (h s) (h u) (h F) (h J) := by
  simp [relation, map_ofNat]

end Maps

/--
@isnad1 id=eq.0h7v.s6.2cf2e8053bae from=translated src=- shape=42026666 vocab=8b48bf5d
-/
lemma quad_change (t p s u F J : K) :
    quad (pChange t p s u F J) (sChange t p s u F J)
      (uChange t p s u F J) (FChange t p s u F J) = quad p s u F := by
  unfold quad pChange sChange uChange FChange
  ring

/--
@isnad1 id=eq.0h8v.s6.f1e623cef025 from=translated src=- shape=cd663d03 vocab=b83503bc
-/
lemma pChange_add (t r p s u F J : K) :
    pChange t (pChange r p s u F J) (sChange r p s u F J)
      (uChange r p s u F J) (FChange r p s u F J) J = pChange (t + r) p s u F J := by
  rw [pChange]
  simp only [quad_change]
  simp only [pChange, sChange, uChange]
  ring

/--
@isnad1 id=eq.0h8v.s6.02ffd69f2ac2 from=translated src=- shape=cd663d03 vocab=b83503bc
-/
lemma sChange_add (t r p s u F J : K) :
    sChange t (pChange r p s u F J) (sChange r p s u F J)
      (uChange r p s u F J) (FChange r p s u F J) J = sChange (t + r) p s u F J := by
  rw [sChange]
  simp only [quad_change]
  simp only [pChange, sChange, uChange, FChange]
  ring

/--
@isnad1 id=eq.0h8v.s6.9ecb7b839e2f from=translated src=- shape=3e9617c3 vocab=b83503bc
-/
lemma uChange_add (t r p s u F J : K) :
    uChange t (pChange r p s u F J) (sChange r p s u F J)
      (uChange r p s u F J) (FChange r p s u F J) J = uChange (t + r) p s u F J := by
  rw [uChange]
  simp only [quad_change]
  simp only [pChange, sChange, uChange, FChange]
  ring

/--
@isnad1 id=eq.0h8v.s6.68c714080af3 from=translated src=- shape=d2af451e vocab=b83503bc
-/
lemma FChange_add (t r p s u F J : K) :
    FChange t (pChange r p s u F J) (sChange r p s u F J)
      (uChange r p s u F J) (FChange r p s u F J) J = FChange (t + r) p s u F J := by
  rw [FChange]
  simp only [quad_change]
  simp only [sChange, uChange, FChange]
  ring

/--
@isnad1 id=eq.0h6v.s5.9820676140d4 from=translated src=- shape=4aa379c4 vocab=c9db50a4
-/
@[simp] lemma pChange_zero (p s u F J : K) : pChange 0 p s u F J = p := by
  simp [pChange]
/--
@isnad1 id=eq.0h6v.s5.187072ee634d from=translated src=- shape=104ec467 vocab=87a6a41e
-/
@[simp] lemma sChange_zero (p s u F J : K) : sChange 0 p s u F J = s := by
  simp [sChange]
/--
@isnad1 id=eq.0h6v.s5.b8bf9bdc75da from=translated src=- shape=0462270d vocab=dab38dfd
-/
@[simp] lemma uChange_zero (p s u F J : K) : uChange 0 p s u F J = u := by
  simp [uChange]
/--
@isnad1 id=eq.0h6v.s5.0f61c8c70943 from=translated src=- shape=66b956b8 vocab=af1dee94
-/
@[simp] lemma FChange_zero (p s u F J : K) : FChange 0 p s u F J = F := by
  simp [FChange]

/--
@isnad1 id=eq.0h6v.s6.fde4fc3bee73 from=translated src=- shape=412bbcbf vocab=0dbc9cc9
-/
lemma uChange_one (p s u F J : K) :
    uChange 1 p s u F J = -relation p s u F J - J := by
  unfold uChange relation
  ring

/--
@isnad1 id=eq.0h6v.s7.b05f313b9897 from=translated src=- shape=96d747dd vocab=e93e3eaf
-/
lemma relation_change_neg_one (p s u F J : K) :
    relation (pChange (-1) p s u F J) (sChange (-1) p s u F J)
      (uChange (-1) p s u F J) (FChange (-1) p s u F J) J = -J - u := by
  have h := uChange_one (pChange (-1) p s u F J) (sChange (-1) p s u F J)
      (uChange (-1) p s u F J) (FChange (-1) p s u F J) J
  rw [uChange_add] at h
  simp only [add_neg_cancel, uChange_zero] at h
  linear_combination h

end StableCoordinate.MatrixChange

end OAI
