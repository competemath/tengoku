#!/bin/sh
# Build the stepper in a scratch directory (a path without spaces; `.lake` never lands in the durable
# folder) and run the three test files with Lean's kernel ON. Usage: run_tests.sh <scratch-dir>
# Output of each file goes to <scratch-dir>/<name>.out; compare with tests/expected/<name>.txt
# (timings are stripped from both).
set -e
export LEAN_SYSROOT=$HOME/.elan/toolchains/leanprover--lean4---v4.34.0-rc2
export PATH=$LEAN_SYSROOT/bin:$PATH
HERE=$(cd "$(dirname "$0")/.." && pwd)
S=${1:?usage: run_tests.sh <scratch-dir>}
mkdir -p "$S/build"
rsync -a --exclude .lake "$HERE/" "$S/build/"
cd "$S/build"                      # holds lean-toolchain
lake build Stepper +Stepper:dynlib checkone 2>&1 | grep -v "deprecated\|^$\|Note:\|^trace" | tail -3
L=.lake/build/lib/lean
for t in More Refuse Env; do
  LEAN_PATH=$L lean --load-dynlib=$L/stepper_Stepper.dylib tests/$t.lean 2>&1 \
    | sed -E 's/"stepper_ms": [0-9.e+-]+, "kernel_ms_in_stepper": [0-9.e+-]+, "max_piece_kernel_ms": [0-9.e+-]+, //; s|^.*tests/||' > "$S/$t.out" || true
  if cmp -s "$S/$t.out" "tests/expected/$t.txt"; then echo "$t: as expected"; else echo "$t: DIFFERS from tests/expected/$t.txt"; fi
done
