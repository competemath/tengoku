#!/bin/sh
# Build the stepper in a scratch directory (a path without spaces; `.lake` never lands in the durable
# folder) and run the tests with Lean's kernel ON. Usage: run_tests.sh <scratch-dir>
# Output of each test goes to <scratch-dir>/<name>.out; compare with tests/expected/<name>.txt
# (timings are stripped from both).
set -e
export LEAN_SYSROOT=$HOME/.elan/toolchains/leanprover--lean4---v4.34.0-rc2
export PATH=$LEAN_SYSROOT/bin:$PATH
HERE=$(cd "$(dirname "$0")/.." && pwd)
S=${1:?usage: run_tests.sh <scratch-dir>}
mkdir -p "$S/build"
rsync -a --exclude .lake "$HERE/" "$S/build/"
cd "$S/build"                      # holds lean-toolchain
lake build Stepper +Stepper:dynlib StepLoad +StepLoad:dynlib checkone 2>&1 | grep -v "deprecated\|^$\|Note:\|^trace" | tail -3
L=$S/build/.lake/build/lib/lean
GEN="--load-dynlib=$L/stepper_StepLoad.dylib --load-dynlib=$L/stepper_Stepper.dylib"
strip() {
  sed -E 's/"stepper_ms": [0-9.e+-]+, "kernel_ms_in_stepper": [0-9.e+-]+, "max_piece_kernel_ms": [0-9.e+-]+, //; s/, "write_ms": [0-9.e+-]+//; s|^.*tests/||'
}
compare() {
  if cmp -s "$S/$1.out" "tests/expected/$1.txt"; then echo "$1: as expected"; else echo "$1: DIFFERS from tests/expected/$1.txt"; fi
}
# 1. in-process mode: the pieces go into the module being compiled
for t in More Refuse Env; do
  LEAN_PATH=$L lean $GEN tests/$t.lean 2>&1 | strip > "$S/$t.out" || true
  compare $t
done
# 2. streaming mode: generator run, then the parts one by one, then the module with the theorems
E=$S/emit
rm -rf "$E"; mkdir -p "$E"; cp lean-toolchain "$E/"; cp tests/EmitDefs.lean tests/EmitMain.lean "$E/"
sed "s|@DIR@|$E|" tests/EmitGen.lean > "$E/EmitGen.lean"
cd "$E"
export LEAN_PATH=$L:$E
{
  lean -o EmitDefs.olean EmitDefs.lean
  lean $GEN EmitGen.lean
  for P in PartsA PartsB PartsC PartsD PartsE; do
    k=0
    while [ -f $P/P$k.lean ]; do
      lean --load-dynlib=$L/stepper_StepLoad.dylib -o $P/P$k.olean $P/P$k.lean || echo "$P part $k FAILED"
      k=$((k+1))
    done
    echo "$P: $k parts compiled"
  done
  for P in PartsA PartsB PartsC PartsD PartsE PartsR; do lean -o $P.olean $P.lean; done
  echo "stack files left: $(find . -name 'stack_*.tmp' | wc -l | tr -d ' ')"
  lean $GEN EmitMain.lean
} 2>&1 | sed "s|$E/||g" | strip > "$S/Emit.out" || true
cd "$S/build"
compare Emit
