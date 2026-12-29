/-
Copyright (c) 2020 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta, Edward Ayers
Changed for Tengoku: copied from Mathlib (leanprover-community/mathlib4 at 3b556f815b81); import paths rewritten.
-/
module -- shake: keep-all

public import Tengoku.Seed.CategoryTheory.Sites.Sieves.Basic
public import Tengoku.Seed.CategoryTheory.Sites.Sieves.Functoriality
public import Tengoku.Seed.CategoryTheory.Sites.Sieves.Presheaf
public import Tengoku.Seed.CategoryTheory.Sites.Sieves.Presieve
public import Tengoku.Seed.CategoryTheory.Sites.Sieves.Shrink

deprecated_module "Use the modules in `Mathlib.CategoryTheory.Sites.Sieves` instead."
  (since := "2026-08-21")
