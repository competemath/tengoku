import Tengoku.OpenaiMath.OAI.GroupTheory.Hyperbolic.Model

namespace OAI

namespace Release075

universe u v

open scoped BigOperators

structure CartesianBlock (I : Type*) (r : ℕ) where
  s : ℕ
  t : ℕ
  hs : r ≤ s
  ht : r ≤ t
  spos : 0 < s
  tpos : 0 < t
  labels : Finset I
  coordinates : labels ≃ ZMod s × ZMod t

end Release075

end OAI
