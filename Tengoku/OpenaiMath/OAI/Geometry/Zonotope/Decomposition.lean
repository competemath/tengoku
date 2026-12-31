import Tengoku

namespace OAI

/-!
The unit cube extruded by the segment from zero to the all-ones vector.
Its decomposition uses the cube and one extrusion cell for every upper facet.
The set definitions are literal subsets of a finite real coordinate space.
-/

noncomputable section
open Set

namespace DiagonalZonotope

variable {ι : Type*}

section AffineCell
variable [DecidableEq ι]

end AffineCell
end DiagonalZonotope

end

end OAI
