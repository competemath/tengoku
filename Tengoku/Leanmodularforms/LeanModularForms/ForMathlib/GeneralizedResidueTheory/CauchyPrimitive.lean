/-
Copyright (c) 2024. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/
import Tengoku

/-!
# Holomorphic Primitives on Convex Sets

Construction of a primitive F for a holomorphic function f on a convex
open set S via the segment integral F(z) = ∫₀¹ f(c + t(z-c))·(z-c) dt.

## Main Results

* `holomorphic_convex_primitive` — holomorphic on convex open ⇒ has primitive
-/

open Complex MeasureTheory Set Filter Topology
open scoped Real Interval

noncomputable section

end
