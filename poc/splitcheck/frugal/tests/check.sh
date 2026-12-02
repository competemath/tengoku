#!/bin/zsh
# check.sh <cut.olean> <reference.olean> <Module.Name> <Decl.name> [more decls]
# Loads the cut module in fresh processes: `#print axioms`, comparison with the reference, kernel replay.
# The toolchain's own binaries are called by path: a bare `lean` in a directory without a lean-toolchain file
# makes elan fetch its default toolchain.
set -e
cut=${1:a}; ref=${2:a}; mod=$3; shift 3
here=${0:a:h}
BIN=${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.0-rc2/bin}
tmp=${cut:h}/.check.$$
mkdir -p $tmp/lib/${${mod//.//}:h}
cp $cut $tmp/lib/${mod//.//}.olean
{ echo "import $mod"; for d in "$@"; do echo "#print axioms $d"; done } > $tmp/Check.lean
echo "--- #print axioms, in a fresh lean importing the written module"
(cd $tmp && LEAN_PATH=$tmp/lib $BIN/lean Check.lean 2>&1 | cut -c1-300)
echo "--- contents against the reference module"
$BIN/lean --run $here/Inspect.lean $cut $ref "$@" || echo "INSPECT: PROBLEM"
echo "--- kernel replay of the whole module (leanchecker $mod)"
(cd $tmp && LEAN_PATH=$tmp/lib $BIN/leanchecker $mod && echo "leanchecker: accepted") 2>&1 | tail -3
rm -r $tmp
