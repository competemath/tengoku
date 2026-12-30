import Tengoku.Nlalib.NLAlib.ForMathlib.Topology.CubicalMaps
import Tengoku.Seed.LinearAlgebra.Finsupp.Supported

/-! Tengoku: the imports are the original's, in the tree's names (the umbrella `Tengoku` made names ambiguous). -/

/-! # Active-edge properties under continuous chain maps

Native supported submodules transport arbitrary active-edge properties.
Injective continuous maps also reflect active edges, so geometric subtype
lifts preserve regularity without introducing any new parameterization.
-/

noncomputable section
open scoped unitInterval
namespace Cubical
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous chain image transports every actual active-edge property
that holds on all the images of the original active edges.
@isnad1 id=mem.1h5v.s9.912cd672c290 from=translated src=- shape=09a09e9b vocab=a0761ddb
-/
theorem mapOne_mem_supported (f : C(X, Y)) (Γ : OneChain X) (S : Set C(I, Y))
    (hΓ : ∀ γ ∈ Γ.support, f.comp γ ∈ S) :
    mapOne f Γ ∈ Finsupp.supported ℤ ℤ S := by
  exact Finsupp.supported_comap_lmapDomain ℤ ℤ (fun γ : C(I, X) => f.comp γ) S hΓ

end Cubical
