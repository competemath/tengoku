#!/bin/zsh
# axioms.sh <module.olean> <Module.Name> [lib dir with its imports]
# In a fresh lean that imports the module: the axioms every constant of the module depends on, one line each.
set -e
ol=${1:a}; mod=$2; extra=$3
BIN=${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.0-rc2/bin}
tmp=${ol:h}/.ax.$$; mkdir -p $tmp/lib/${${mod//.//}:h}; cp $ol $tmp/lib/${mod//.//}.olean
cat > $tmp/Ax.lean <<EOT
import $mod
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? \`$mod | throwError "module not found"
  let names := env.header.moduleData[idx.toNat]!.constNames.qsort (fun a b => a.toString < b.toString)
  for n in names do
    IO.println s!"{n}: {(← collectAxioms n).toList}"
EOT
(cd $tmp && LEAN_PATH=$tmp/lib${extra:+:$extra} $BIN/lean Ax.lean 2>&1)
rm -r $tmp
