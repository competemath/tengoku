import Tengoku.Seed.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Tengoku.Seed.Algebra.MvPolynomial.CommRing

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

open Polynomial
open scoped Polynomial.Bivariate

noncomputable section

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

def ψDbl (n : ℤ) : R[X][Y] :=
  complEDS₂ W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) n

def twoω (n : ℤ) : R[X][Y] :=
  W.ψDbl n - W.ψ n * (C (C W.a₁) * W.φ n + C (C W.a₃) * W.ψ n ^ 2)

namespace Universal

abbrev Poly : Type := MvPolynomial (Fin 5) ℤ

def curve : WeierstrassCurve Poly :=
  ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4⟩

def specialize (W : WeierstrassCurve R) : Poly →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]

/--
@isnad1 id=eq.0h2v.s6.0ea585b0f0b0 from=translated src=- shape=508947fd vocab=a03c4dd0
-/
@[simp] lemma specialize_X_zero : specialize W (MvPolynomial.X 0) = W.a₁ := by simp [specialize]
/--
@isnad1 id=eq.0h2v.s6.29e2e3291d87 from=translated src=- shape=508947fd vocab=8c8cb63d
-/
@[simp] lemma specialize_X_one : specialize W (MvPolynomial.X 1) = W.a₂ := by simp [specialize]
/--
@isnad1 id=eq.0h2v.s6.badbdd29f03d from=translated src=- shape=508947fd vocab=c8c3cb8d
-/
@[simp] lemma specialize_X_two : specialize W (MvPolynomial.X 2) = W.a₃ := by simp [specialize]
/--
@isnad1 id=eq.0h2v.s6.f5de5a00431a from=translated src=- shape=508947fd vocab=0879b174
-/
@[simp] lemma specialize_X_three : specialize W (MvPolynomial.X 3) = W.a₄ := by simp [specialize]
/--
@isnad1 id=eq.0h2v.s6.d515e9b579d1 from=translated src=- shape=508947fd vocab=f29d451e
-/
@[simp] lemma specialize_X_four : specialize W (MvPolynomial.X 4) = W.a₆ := by simp [specialize]

/--
@isnad1 id=eq.0h2v.s5.a6247d34a56c from=translated src=- shape=b9656c4e vocab=b99d5cee
-/
lemma map_specialize : curve.map (specialize W) = W := by
  rcases W with ⟨a₁, a₂, a₃, a₄, a₆⟩
  simp [curve, specialize, WeierstrassCurve.map]

def halveCoeff (r : Poly) : Poly :=
  AddMonoidAlgebra.ofCoeff
    (Finsupp.mapRange (fun z : ℤ => z / 2) (by simp) (AddMonoidAlgebra.coeff r))

/--
@isnad1 id=eq.0h0v.s6.e7d775a22b85 from=translated src=- shape=3c26ae4f vocab=eddcb20e
-/
@[simp] lemma halveCoeff_zero : halveCoeff 0 = 0 := by
  simp [halveCoeff]

end Universal

section Map

variable {S : Type*} [CommRing S] (f : R →+* S)

end Map

end WeierstrassCurve

end
