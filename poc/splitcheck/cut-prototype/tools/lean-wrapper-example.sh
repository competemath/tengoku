#!/bin/zsh
# How to get between Lake and Lean without touching a package's lakefile (tested with Lake 5 / Lean 4.34.0-rc2):
#   1. make a directory that looks like a toolchain: symlink lib/ include/ src/ share/ and every bin/* of the real
#      toolchain into it, except bin/lean, which is this script;
#   2. run   LAKE_OVERRIDE_LEAN=true LEAN_SYSROOT=<that directory> <real toolchain>/bin/lake build
# Lake then calls this script once per module:
#   lean <M.lean> -o <M.olean> -i <M.ilean> -c <M.c> --setup <M.setup.json> --json
# Here the pipeline can cap memory, edit the setup file (add `import CutAuto`), drop `-i`, or switch to the cut flow
# when the plain run fails.
REAL=${REAL_LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.0-rc2/bin/lean}
exec $REAL "$@"
