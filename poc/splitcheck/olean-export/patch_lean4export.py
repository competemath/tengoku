#!/usr/bin/env python3
"""Turn a checkout of lean4export into `olean-export`: export ONE compiled module from its own files.

Stock lean4export imports the module and everything it imports, and keeps one table of every expression
it has printed; on a big library that is where the memory goes. A compiled module file is self-contained
data: it names the constants of other modules, it does not point into them. So one module can be read and
printed with nothing else loaded. What it uses from other modules stays a name (the splitter fills those in
from the other modules' own exports).

    patch_lean4export.py <lean4export checkout>
    <checkout>/.lake/build/bin/lean4export Foo.olean [Foo.olean.server Foo.olean.private] > Foo.ndjson
    <checkout>/.lake/build/bin/lean4export --batch LIST       # many modules, one process, one at a time
    <checkout>/.lake/build/bin/lean4export --imports LIST     # what each compiled file imports, as JSON lines

Same idea as emissary's patch-lean4export.py: a few textual edits to a pinned commit, each of which must apply.
"""
import sys

MAIN = '''import Export
open Lean

/-- Export one compiled module from its own files: `.olean`, then (for a module-system file) `.olean.server`
and `.olean.private`, whose last part holds every declaration in full. Nothing it imports is loaded.
Returns the mapped files, so a caller that is done with them can unmap them. -/
def exportOne (files : Array System.FilePath) : IO (Array CompactedRegion) := do
  let parts ← readModuleDataParts files
  let some (mod, _) := parts.back? | throw <| IO.userError "no module file given"
  let consts : Std.HashMap Name ConstantInfo := mod.constants.foldl (init := {}) fun m c => m.insert c.name c
  M.run (fun n => consts[n]?) do
    initState mod.constants ["--ignore-missing"]
    dumpMetadata
    for c in mod.constNames do
      -- `partial` helpers are not part of the logic and no kernel takes them; stock lean4export never
      -- reaches them either (unsafe ones are already skipped by `dumpConstant`)
      if (consts[c]?.map (·.isPartial)).getD false then continue
      modify (fun st => { st with noMDataExprs := {} })
      dumpConstant c
  return parts.map (·.2)

/-- Many modules in one process, one after the other. Each line of `list` is tab-separated:
the output file, then the module's files. A module's files are unmapped before the next one is read,
so memory stays at the size of one module however many there are. -/
unsafe def exportBatch (list : System.FilePath) : IO Unit := do
  for line in (← IO.FS.lines list) do
    let cols := line.splitOn "\\t"
    let some out := cols.head? | continue
    if out.isEmpty then continue
    let files := cols.tail.toArray.map System.FilePath.mk
    let regions ← IO.FS.withFile out .write fun h =>
      IO.withStdout (IO.FS.Stream.ofHandle h) (exportOne files)
    for r in regions.reverse do r.free

/-- The modules each compiled module imports: one JSON line per file named in `list`. -/
unsafe def importsBatch (list : System.FilePath) : IO Unit := do
  for file in (← IO.FS.lines list) do
    if file.isEmpty then continue
    let (mod, region) ← readModuleData file
    -- unescaped: a module called `Geometry.«2d»` lives in the file Geometry/2d.olean
    IO.println (Json.arr (mod.imports.map fun i => Json.str (i.module.toString (escape := false)))).compress
    region.free

unsafe def main (args : List String) : IO Unit := do
  match args with
  | ["--imports", list] => importsBatch list
  | ["--batch", list] => exportBatch list
  | [] => throw <| IO.userError "usage: lean4export <Module.olean> [<Module.olean.server> <Module.olean.private>] | --batch <list> | --imports <list>"
  | fs => discard <| exportOne (fs.toArray.map System.FilePath.mk)
'''

EDITS = [
    ("structure Context where\n  env : Environment", "structure Context where\n  find? : Name → Option ConstantInfo"),
    ("def M.run (env : Environment) (act : M α) : IO α :=", "def M.run (find? : Name → Option ConstantInfo) (act : M α) : IO α :="),
    ("ReaderT.run (r := { env }) do", "ReaderT.run (r := { find? }) do"),
    ("def initState (env : Environment) (cliOptions : List String := []) : M Unit := do", "def initState (consts : Array ConstantInfo) (cliOptions : List String := []) : M Unit := do"),
    ("  for (_, constInfo) in env.constants do", "  for constInfo in consts do"),
]


def main():
    root = sys.argv[1]
    path = f"{root}/Export.lean"
    src = open(path).read()
    for old, new in EDITS:
        if src.count(old) != 1:
            sys.exit(f"patch: expected exactly one {old!r}, found {src.count(old)}")
        src = src.replace(old, new)
    n = src.count("(← read).env.find?")
    if n == 0:
        sys.exit("patch: no environment lookups found")
    src = src.replace("(← read).env.find?", "(← read).find?")
    if ".env" in src.replace("lake env", ""):
        sys.exit("patch: an environment use is left over")
    open(path, "w").write(src)
    open(f"{root}/Main.lean", "w").write(MAIN)
    print(f"patched: {len(EDITS)} edits, {n} lookups redirected, new Main.lean")


if __name__ == "__main__":
    main()
