/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro
Changed for Tengoku: copied from Mathlib (leanprover-community/mathlib4 at 3b556f815b81); import paths rewritten.
-/
module

public import Tengoku.Seed.Topology.MetricSpace.Basic
public import Tengoku.Seed.Topology.Order.Real

import Tengoku.Seed.Topology.Order.MonotoneContinuity

/-!
# `ENNReal` is metrizable

## Implementation notes

This file currently only contains results on `ENNReal` but is named `Real.lean`
to make it clear we can accept more `(E)(NN)Real` results.
-/

public section

namespace ENNReal

open NNReal TopologicalSpace

instance : MetrizableSpace ENNReal :=
  orderIsoUnitIntervalBirational.toHomeomorph.isEmbedding.metrizableSpace

end ENNReal
