import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.Definitions
import Tengoku.OpenaiMath.OAI.AlgebraicGeometry.StableCoordinate.MatrixChange
import Tengoku

namespace OAI

/-!
# Polynomial presentation, with arbitrary additional independent variables

The source variables in `P n` are `p,s,u,F,J`, in that order, followed by
`n` independent variables.  The matrix transformation leaves those extra
variables fixed.  In particular `n=0` gives the unstabilized presentation and
`n=1` supplies the presentation needed in the one-variable stabilization.
-/

namespace StableCoordinate.Presentation

open MvPolynomial MatrixChange

noncomputable section

abbrev P (n : ℕ) := R (5 + n)

def p (n : ℕ) : P n := X ((0 : Fin 5).castAdd n)
def s (n : ℕ) : P n := X ((1 : Fin 5).castAdd n)
def u (n : ℕ) : P n := X ((2 : Fin 5).castAdd n)
def F (n : ℕ) : P n := X ((3 : Fin 5).castAdd n)
def J (n : ℕ) : P n := X ((4 : Fin 5).castAdd n)
def x (n : ℕ) : P n := quad (p n) (s n) (u n) (F n)
def H (n : ℕ) : P n := relation (p n) (s n) (u n) (F n) (J n)
def relationIdeal (n : ℕ) : Ideal (P n) := Ideal.span {H n}
abbrev A (n : ℕ) := P n ⧸ relationIdeal n

def changeCoords (n : ℕ) (t : ℂ) : Fin 5 → P n :=
  ![pChange (C t) (p n) (s n) (u n) (F n) (J n),
    sChange (C t) (p n) (s n) (u n) (F n) (J n),
    uChange (C t) (p n) (s n) (u n) (F n) (J n),
    FChange (C t) (p n) (s n) (u n) (F n) (J n), J n]

def changeHom (n : ℕ) (t : ℂ) : P n →ₐ[ℂ] P n :=
  aeval (Fin.addCases (changeCoords n t) (fun i : Fin n => X (i.natAdd 5)))

/--
@isnad1 id=eq.0h3v.s9.57c7b965390d from=translated src=- shape=5633a188 vocab=dae4e693
-/
@[simp] lemma changeHom_C (n : ℕ) (t c : ℂ) : changeHom n t (C c) = C c := by
  simp [changeHom]

/--
@isnad1 id=eq.0h3v.s8.1ffb50b7a531 from=translated src=- shape=1cdca12c vocab=5baebe32
-/
@[simp] lemma changeHom_X_left (n : ℕ) (t : ℂ) (i : Fin 5) :
    changeHom n t (X (i.castAdd n)) = changeCoords n t i := by
  simp [changeHom]

/--
@isnad1 id=eq.0h3v.s8.d4d55cb60bd6 from=translated src=- shape=82876ca5 vocab=4339aa66
-/
@[simp] lemma changeHom_X_right (n : ℕ) (t : ℂ) (i : Fin n) :
    changeHom n t (X (i.natAdd 5)) = X (i.natAdd 5) := by
  simp [changeHom]

/--
@isnad1 id=eq.0h2v.s9.f22830dc3765 from=translated src=- shape=b9c674fc vocab=f511370e
-/
@[simp] lemma changeHom_p (n : ℕ) (t : ℂ) :
    changeHom n t (p n) = pChange (C t) (p n) (s n) (u n) (F n) (J n) := by
  simp [p, changeCoords]
/--
@isnad1 id=eq.0h2v.s9.9a6c69be3959 from=translated src=- shape=64664a52 vocab=51b438af
-/
@[simp] lemma changeHom_s (n : ℕ) (t : ℂ) :
    changeHom n t (s n) = sChange (C t) (p n) (s n) (u n) (F n) (J n) := by
  simp [s, changeCoords]
/--
@isnad1 id=eq.0h2v.s9.deec5e63d4a3 from=translated src=- shape=0be00b62 vocab=dbf809e8
-/
@[simp] lemma changeHom_u (n : ℕ) (t : ℂ) :
    changeHom n t (u n) = uChange (C t) (p n) (s n) (u n) (F n) (J n) := by
  simp [u, changeCoords]
/--
@isnad1 id=eq.0h2v.s9.f23227e59353 from=translated src=- shape=8f749b31 vocab=71921eb0
-/
@[simp] lemma changeHom_F (n : ℕ) (t : ℂ) :
    changeHom n t (F n) = FChange (C t) (p n) (s n) (u n) (F n) (J n) := by
  simp [F, changeCoords]
/--
@isnad1 id=eq.0h2v.s8.0b8fa7fd96d6 from=translated src=- shape=3281c36d vocab=b29c0e1f
-/
@[simp] lemma changeHom_J (n : ℕ) (t : ℂ) : changeHom n t (J n) = J n := by
  simp [J, changeCoords]

/--
@isnad1 id=eq.0h3v.s8.4ccfa095fd57 from=translated src=- shape=6ea58a0f vocab=11feb814
-/
lemma changeHom_comp (n : ℕ) (t r : ℂ) :
    (changeHom n t).comp (changeHom n r) = changeHom n (r + t) := by
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j <;>
      simp [AlgHom.comp_apply, changeCoords,
        pChange_add, sChange_add, uChange_add, FChange_add, map_add]
  · simp

/--
@isnad1 id=eq.0h1v.s8.b0b75ae3a4fe from=translated src=- shape=12093c0d vocab=13495e30
-/
lemma changeHom_zero (n : ℕ) : changeHom n 0 = AlgHom.id ℂ (P n) := by
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j <;> simp [changeCoords, p, s, u, F, J]
  · simp

/-- The source's inverse matrix substitution, regarded as an algebra automorphism.
It carries the original hypersurface equation to `-J-u`.-/
def matrixEquiv (n : ℕ) : P n ≃ₐ[ℂ] P n :=
  AlgEquiv.ofAlgHom (changeHom n (-1)) (changeHom n 1)
    (by rw [changeHom_comp]; simpa using changeHom_zero n)
    (by rw [changeHom_comp]; simpa using changeHom_zero n)

/--
@isnad1 id=eq.0h2v.s10.f946a77d62cd from=translated src=- shape=e4aefb8d vocab=c6492862
-/
@[simp] lemma matrixEquiv_apply (n : ℕ) (v : P n) :
    matrixEquiv n v = changeHom n (-1) v := rfl

/--
@isnad1 id=eq.0h2v.s10.f275dba63aec from=translated src=- shape=41fce2f9 vocab=af3c4112
-/
@[simp] lemma matrixEquiv_symm_apply (n : ℕ) (v : P n) :
    (matrixEquiv n).symm v = changeHom n 1 v := rfl

/--
@isnad1 id=eq.0h1v.s9.432150eaf701 from=translated src=- shape=06e3977f vocab=759caef0
-/
lemma matrixEquiv_H (n : ℕ) : matrixEquiv n (H n) = -J n - u n := by
  simp [H, relation_change_neg_one]

/-- Set the transformed variable `u` equal to `-J` and retain all other variables.-/
def eliminateHom (n : ℕ) : P n →ₐ[ℂ] R (4 + n) :=
  aeval (Fin.addCases
    ![X ((0 : Fin 4).castAdd n), X ((1 : Fin 4).castAdd n),
      -X ((3 : Fin 4).castAdd n), X ((2 : Fin 4).castAdd n), X ((3 : Fin 4).castAdd n)]
    (fun i : Fin n => X (i.natAdd 4)))

/-- Include the four retained variables and all the extra variables.-/
def includeHom (n : ℕ) : R (4 + n) →ₐ[ℂ] P n :=
  aeval (Fin.addCases ![p n, s n, F n, J n] (fun i : Fin n => X (i.natAdd 5)))

/--
@isnad1 id=eq.0h1v.s8.887f4ade071a from=translated src=- shape=6a717379 vocab=81694d82
-/
@[simp] lemma eliminateHom_p (n : ℕ) : eliminateHom n (p n) = X ((0 : Fin 4).castAdd n) := by
  simp [eliminateHom, p]
/--
@isnad1 id=eq.0h1v.s8.668235790c4f from=translated src=- shape=6a717379 vocab=fbcc3fa2
-/
@[simp] lemma eliminateHom_s (n : ℕ) : eliminateHom n (s n) = X ((1 : Fin 4).castAdd n) := by
  simp [eliminateHom, s]
/--
@isnad1 id=eq.0h1v.s9.3a9ccf9f5720 from=translated src=- shape=95df11a1 vocab=40bf717a
-/
@[simp] lemma eliminateHom_u (n : ℕ) : eliminateHom n (u n) = -X ((3 : Fin 4).castAdd n) := by
  simp [eliminateHom, u]
/--
@isnad1 id=eq.0h1v.s8.b6702bad50bc from=translated src=- shape=6a717379 vocab=c8577813
-/
@[simp] lemma eliminateHom_F (n : ℕ) : eliminateHom n (F n) = X ((2 : Fin 4).castAdd n) := by
  simp [eliminateHom, F]
/--
@isnad1 id=eq.0h1v.s8.ce8ceeaaf6f1 from=translated src=- shape=6a717379 vocab=fabf7763
-/
@[simp] lemma eliminateHom_J (n : ℕ) : eliminateHom n (J n) = X ((3 : Fin 4).castAdd n) := by
  simp [eliminateHom, J]

/--
@isnad1 id=eq.0h2v.s8.8a71bd7668c6 from=translated src=- shape=91a3feec vocab=013624ab
-/
@[simp] lemma eliminateHom_X_right (n : ℕ) (i : Fin n) :
    eliminateHom n (X (i.natAdd 5)) = X (i.natAdd 4) := by
  simp [eliminateHom]
/--
@isnad1 id=eq.0h2v.s8.ebcc6f551113 from=translated src=- shape=69e0e4cb vocab=6608d639
-/
@[simp] lemma includeHom_X_right (n : ℕ) (i : Fin n) :
    includeHom n (X (i.natAdd 4)) = X (i.natAdd 5) := by
  simp [includeHom]

/--
@isnad1 id=eq.0h1v.s9.12c05c3f75c9 from=translated src=- shape=088cac4f vocab=c1f73563
-/
lemma eliminateHom_includeHom (n : ℕ) :
    (eliminateHom n).comp (includeHom n) = AlgHom.id ℂ (R (4+n)) := by
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j <;> simp [includeHom]
  · simp

/-- Quotient projection for the source hypersurface.-/
def mk (n : ℕ) : P n →ₐ[ℂ] A n := Ideal.Quotient.mkₐ ℂ (relationIdeal n)

/--
@isnad1 id=eq.0h1v.s9.e5a53b77b942 from=translated src=- shape=dcf428db vocab=d50b5e0c
-/
@[simp] lemma mk_H (n : ℕ) : mk n (H n) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (by simp)

/-- Evaluation in the explicit four-variable polynomial presentation.-/
def polynomialMap (n : ℕ) : P n →ₐ[ℂ] R (4+n) :=
  (eliminateHom n).comp (matrixEquiv n).toAlgHom

/--
@isnad1 id=eq.0h1v.s9.759501970ab4 from=translated src=- shape=da1d8eff vocab=64da6bbb
-/
@[simp] lemma polynomialMap_H (n : ℕ) : polynomialMap n (H n) = 0 := by
  change eliminateHom n (matrixEquiv n (H n)) = 0
  rw [matrixEquiv_H]
  simp

/-- The source quotient maps to the four-variable polynomial presentation.-/
def toPolynomial (n : ℕ) : A n →ₐ[ℂ] R (4+n) :=
  Ideal.Quotient.liftₐ (relationIdeal n) (polynomialMap n) (by
    apply (Ideal.span_singleton_le_iff_mem (RingHom.ker (polynomialMap n).toRingHom)).mpr
    exact polynomialMap_H n)

/--
@isnad1 id=eq.0h2v.s10.1f8d52808ff8 from=translated src=- shape=dd18239f vocab=1666fb9f
-/
@[simp] lemma toPolynomial_mk (n : ℕ) (v : P n) :
    toPolynomial n (mk n v) = polynomialMap n v := rfl

/-- The inverse polynomial presentation uses the forward matrix coordinates upstairs.-/
def fromPolynomial (n : ℕ) : R (4+n) →ₐ[ℂ] A n :=
  (mk n).comp ((matrixEquiv n).symm.toAlgHom.comp (includeHom n))

/--
@isnad1 id=eq.0h1v.s9.4ba2abe97638 from=translated src=- shape=088cac4f vocab=ce368b89
-/
lemma toPolynomial_fromPolynomial (n : ℕ) :
    (toPolynomial n).comp (fromPolynomial n) = AlgHom.id ℂ (R (4+n)) := by
  apply AlgHom.ext
  intro r
  simp only [AlgHom.comp_apply, fromPolynomial, toPolynomial_mk, polynomialMap, AlgHom.id_apply]
  change eliminateHom n ((matrixEquiv n) ((matrixEquiv n).symm (includeHom n r))) = r
  rw [AlgEquiv.apply_symm_apply]
  exact DFunLike.congr_fun (eliminateHom_includeHom n) r

/--
@isnad1 id=eq.0h1v.s11.18acb309a22d from=translated src=- shape=e8f6ec4f vocab=4f34cd9b
-/
lemma mk_matrix_symm_include_eliminate (n : ℕ) :
    ((mk n).comp (matrixEquiv n).symm.toAlgHom).comp
      ((includeHom n).comp (eliminateHom n)) =
    (mk n).comp (matrixEquiv n).symm.toAlgHom := by
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j
    · simp [AlgHom.comp_apply, eliminateHom, includeHom, p]
    · simp [AlgHom.comp_apply, eliminateHom, includeHom, s]
    · change mk n ((matrixEquiv n).symm (includeHom n (eliminateHom n (u n)))) =
        mk n ((matrixEquiv n).symm (u n))
      have hj : includeHom n (X ((3 : Fin 4).castAdd n)) = J n := by simp [includeHom]
      rw [eliminateHom_u, map_neg, hj]
      simp only [map_neg, matrixEquiv_symm_apply, changeHom_J, changeHom_u, map_one]
      rw [uChange_one]
      change -(mk n (J n)) = mk n (-H n - J n)
      simp
    · simp [AlgHom.comp_apply, eliminateHom, includeHom, F]
    · simp [AlgHom.comp_apply, eliminateHom, includeHom, J]
  · simp [AlgHom.comp_apply]

/--
@isnad1 id=eq.0h1v.s9.2bb3ce53a1df from=translated src=- shape=0ec360a9 vocab=ce368b89
-/
lemma fromPolynomial_toPolynomial (n : ℕ) :
    (fromPolynomial n).comp (toPolynomial n) = AlgHom.id ℂ (A n) := by
  apply Ideal.Quotient.algHom_ext ℂ
  apply AlgHom.ext
  intro v
  change fromPolynomial n (toPolynomial n (mk n v)) = mk n v
  rw [toPolynomial_mk]
  change mk n ((matrixEquiv n).symm (includeHom n
    (eliminateHom n ((matrixEquiv n) v)))) = mk n v
  have h := DFunLike.congr_fun (mk_matrix_symm_include_eliminate n) ((matrixEquiv n) v)
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using h

/-- Proposition 2.1, stable under adjoining any number of independent variables.-/
def polynomialPresentation (n : ℕ) : A n ≃ₐ[ℂ] R (4+n) :=
  AlgEquiv.ofAlgHom (toPolynomial n) (fromPolynomial n)
    (toPolynomial_fromPolynomial n) (fromPolynomial_toPolynomial n)

/--
@isnad1 id=eq.0h2v.s11.808a602503a7 from=translated src=- shape=a73aebba vocab=72a3ef36
-/
@[simp] lemma polynomialPresentation_mk (n : ℕ) (v : P n) :
    polynomialPresentation n (mk n v) = polynomialMap n v := rfl

/-- The distinguished source variable is exactly the polynomial in the question,
renamed into the first four variables; the extra variables are not involved.
@isnad1 id=eq.0h1v.s11.fde3a31e71bb from=translated src=- shape=273febe1 vocab=045e825b
-/
lemma polynomialPresentation_p (n : ℕ) :
    polynomialPresentation n (mk n (p n)) =
      MvPolynomial.rename (Fin.castAdd n : Fin 4 → Fin (4+n)) StableCoordinate.f := by
  rw [polynomialPresentation_mk]
  simp [polynomialMap, pChange, quad, StableCoordinate.f, StableCoordinate.Q, map_ofNat]
  ring

/--
@isnad1 id=eq.0h2v.s10.2f1df9d0f6c2 from=translated src=- shape=b3105278 vocab=6b9675f9
-/
@[simp] lemma polynomialPresentation_extra (n : ℕ) (i : Fin n) :
    polynomialPresentation n (mk n (X (i.natAdd 5))) = X (i.natAdd 4) := by
  simp [polynomialMap]

/-- The unstabilized polynomial presentation.-/
abbrev originalPresentation : A 0 ≃ₐ[ℂ] R 4 := polynomialPresentation 0

/--
@isnad1 id=eq.0h0v.s10.ffcdec985171 from=translated src=- shape=aa3fef8d vocab=bd19b7ec
-/
lemma originalPresentation_p : originalPresentation (mk 0 (p 0)) = StableCoordinate.f := by
  simpa using polynomialPresentation_p 0

/-- The same presentation after adjoining one independent variable.-/
abbrev stabilizedPresentation : A 1 ≃ₐ[ℂ] R 5 := polynomialPresentation 1

end
end StableCoordinate.Presentation

end OAI
