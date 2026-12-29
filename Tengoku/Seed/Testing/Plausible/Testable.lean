/-
Copyright (c) 2022 Henrik Böving. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving, Simon Hudon
Changed for Tengoku: copied from Mathlib (leanprover-community/mathlib4 at 3b556f815b81); import paths rewritten.
-/
module

public meta import Tengoku.Seed.Basic.Logic.Basic
public meta import Tengoku.Seed.Testing.Random.Testable

import Tengoku.Seed.Tactic.Basic
import Tengoku.Seed.Testing.Random.Gen

/-!
# `Plausible`: `Testable` and `PrintableProb` instances

This module contains `Plausible.Testable` and `Plausible.PrintableProb` instances for mathlib types.
-/

public section

namespace Plausible

namespace Testable

open TestResult

meta instance factTestable {p : Prop} [Testable p] : Testable (Fact p) where
  run cfg min := do
    let h ← runProp p cfg min
    pure <| iff fact_iff h

end Testable

section PrintableProp

meta instance Fact.printableProp {p : Prop} [PrintableProp p] : PrintableProp (Fact p) where
  printProp := printProp p

end PrintableProp

end Plausible
