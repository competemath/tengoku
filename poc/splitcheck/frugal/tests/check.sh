#!/bin/zsh
# check.sh <cut.olean> <reference.olean> <Module.Name> <Decl.name> [more decls]
# Loads the cut module in fresh processes: `#print axioms`, comparison with the reference, kernel replay.
# The toolchain's own binaries are called by path: a bare `lean` in a directory without a lean-toolchain file
# makes elan fetch its default toolchain. EXTRA_LIB=<dir>: where the modules it imports are, if any.
set -e
cut=${1:a}; ref=${2:a}; mod=$3; shift 3
here=${0:a:h}; . $here/env.sh
BIN=$LEAN_BIN
tmp=${cut:h}/.check.$$
mkdir -p $tmp/lib/${${mod//.//}:h}
[ -n "$EXTRA_LIB" ] && cp -R $EXTRA_LIB/. $tmp/lib/   # the modules it imports (one search-path entry per package)
cp $cut $tmp/lib/${mod//.//}.olean
{ echo "import $mod"; for d in "$@"; do echo "#print axioms $d"; done } > $tmp/Check.lean
echo "--- #print axioms, in a fresh lean importing the written module"
(cd $tmp && LEAN_PATH=$tmp/lib $BIN/lean Check.lean 2>&1 | cut -c1-300)
echo "--- contents against the reference module"
$BIN/lean --run $here/Inspect.lean $cut $ref "$@" || echo "INSPECT: PROBLEM"
echo "--- kernel replay of the whole module (leanchecker $mod)"
(cd $tmp && LEAN_PATH=$tmp/lib $BIN/leanchecker $mod && echo "leanchecker: accepted") 2>&1 | tail -3
rm -r $tmp
