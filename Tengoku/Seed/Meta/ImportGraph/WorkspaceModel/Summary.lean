/-
Copyright (c) 2026 Thomas R. Murrills. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas R. Murrills
Changed for Tengoku: copied from import-graph (leanprover-community/import-graph at f056aa77bfb9); import paths rewritten.
-/
module

public import Tengoku.Seed.Meta.ImportGraph.WorkspaceModel.Summary.Core
public import Tengoku.Seed.Meta.ImportGraph.WorkspaceModel.Summary.Get

/-!
Importing this file downstream is "safe", and introduces the following small Lake dependencies
for its public field types:
```
public import Lake.Config.Glob
public import Lake.Util.Version
```
These provide `Glob` and `ToolchainVer` in `WorkspaceSummary` field types. Cache validation also
uses `Lake.Build.Trace` for hashing. None of these imports brings in Lake workspace loading or
the build type-family axioms.

For Lake interaction with `WorkspaceSummary`, import `ImportGraphLake.WorkspaceSummary`.
-/
