#!/usr/bin/env python3
"""Turn a checkout of lean4export into `olean-export`: export ONE compiled module from its own `.olean` files.

Nothing imported by the module is loaded in memory, and each CompactedRegion is freed (`r.free`) immediately
before the next module starts, keeping memory flat at the size of one single module.
"""

from __future__ import annotations

import os
import sys

MAIN = """import Export
open Lean

def exportOne (files : Array System.FilePath) : IO (Array CompactedRegion) := do
  let parts ← readModuleDataParts files
  let some (mod, _) := parts.back? | throw <| IO.userError "no module file given"
  let consts : Std.HashMap Name ConstantInfo := mod.constants.foldl (init := {}) fun m c => m.insert c.name c
  M.run (fun n => consts[n]?) do
    initState mod.constants ["--ignore-missing"]
    dumpMetadata
    for c in mod.constNames do
      if (consts[c]?.map (·.isPartial)).getD false then continue
      modify (fun st => { st with noMDataExprs := {} })
      dumpConstant c
  return parts.map (·.2)

unsafe def exportBatch (list : System.FilePath) : IO Unit := do
  for line in (← IO.FS.lines list) do
    let cols := line.splitOn "\\t"
    let some out := cols.head? | continue
    if out.isEmpty then continue
    let files := cols.tail.toArray.map System.FilePath.mk
    let regions ← IO.FS.withFile out .write fun h =>
      IO.withStdout (IO.FS.Stream.ofHandle h) (exportOne files)
    for r in regions.reverse do r.free

unsafe def importsBatch (list : System.FilePath) : IO Unit := do
  for file in (← IO.FS.lines list) do
    if file.isEmpty then continue
    let (mod, region) ← readModuleData file
    IO.println (Json.arr (mod.imports.map fun i => Json.str i.module.toString)).compress
    region.free

unsafe def main (args : List String) : IO Unit := do
  match args with
  | ["--imports", list] => importsBatch list
  | ["--batch", list] => exportBatch list
  | [] => throw <| IO.userError "usage: lean4export <Module.olean> [...] | --batch <list> | --imports <list>"
  | fs => discard <| exportOne (fs.toArray.map System.FilePath.mk)
"""

EDITS = [
    ("structure Context where\n  env : Environment", "structure Context where\n  find? : Name → Option ConstantInfo"),
    ("def M.run (env : Environment) (act : M α) : IO α :=", "def M.run (find? : Name → Option ConstantInfo) (act : M α) : IO α :="),
    ("ReaderT.run (r := { env }) do", "ReaderT.run (r := { find? }) do"),
    (
        "def initState (env : Environment) (cliOptions : List String := []) : M Unit := do",
        "def initState (consts : Array ConstantInfo) (cliOptions : List String := []) : M Unit := do",
    ),
    ("  for (_, constInfo) in env.constants do", "  for constInfo in consts do"),
]


def patch_checkout(root_dir: str) -> str:
    root = os.path.realpath(root_dir)
    if not os.path.isdir(root):
        sys.exit(f"patch_lean4export: directory not found: {root}")
    export_path = os.path.realpath(os.path.join(root, "Export.lean"))
    main_path = os.path.realpath(os.path.join(root, "Main.lean"))
    if os.path.dirname(export_path) != root or os.path.dirname(main_path) != root:
        sys.exit("patch_lean4export: refusing symlink outside checkout root")
    if not os.path.isfile(export_path):
        sys.exit(f"patch_lean4export: Export.lean not found in {root}")

    with open(export_path, encoding="utf-8") as f:
        src = f.read()

    if "find? : Name → Option ConstantInfo" in src:
        msg = "olean-export: already patched"
        print(msg)
        return msg

    for old, new in EDITS:
        if src.count(old) != 1:
            sys.exit(f"patch_lean4export: expected 1 occurrence of {old!r}, found {src.count(old)}")
        src = src.replace(old, new, 1)
    n = src.count("(← read).env.find?")
    if n == 0:
        sys.exit("patch_lean4export: no environment lookups found")
    src = src.replace("(← read).env.find?", "(← read).find?")
    if ".env" in src.replace("lake env", ""):
        sys.exit("patch_lean4export: an environment use is left over")

    with open(export_path, "w", encoding="utf-8") as f:
        f.write(src)
    with open(main_path, "w", encoding="utf-8") as f:
        f.write(MAIN)
    msg = f"patched: {len(EDITS)} edits, {n} lookups redirected, new Main.lean"
    print(msg)
    return msg


def main(argv: list[str] | None = None) -> None:
    args = sys.argv[1:] if argv is None else argv
    target = os.environ.get("OLEAN_EXPORT_CHECKOUT") or (args[0] if args else "")
    if not target:
        sys.exit("usage: patch_lean4export.py <lean4export-checkout> (or set OLEAN_EXPORT_CHECKOUT)")
    patch_checkout(target)


if __name__ == "__main__":
    main()
