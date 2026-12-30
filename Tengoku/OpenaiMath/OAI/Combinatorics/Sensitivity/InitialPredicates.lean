import Tengoku.OpenaiMath.OAI.Combinatorics.Sensitivity.HammingBase
import Tengoku.OpenaiMath.OAI.Combinatorics.Sensitivity.RecursiveProfiles
import Tengoku.OpenaiMath.OAI.Combinatorics.Sensitivity.Basic

namespace OAI

/-! The separated Hamming-ball predicates and their explicit sensitive blocks. -/

noncomputable section
open scoped Classical

namespace Paper320

def baseBlock {M L : ℕ} (j : Fin M) : Finset (Fin M × Fin L) :=
  Finset.univ.filter fun p => p.1 = j

end Paper320

end

end OAI
