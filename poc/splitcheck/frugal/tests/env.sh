# Source this first in every shell:  . tests/env.sh
# It puts the pinned toolchain's own binaries in front of elan's proxies and fixes LEAN_SYSROOT. Without it, any
# program that asks `lean --print-prefix` (the frugal front end does, through `findSysroot`) in a directory with
# no lean-toolchain file makes elan download its default toolchain.
export LEAN_SYSROOT=$HOME/.elan/toolchains/leanprover--lean4---v4.34.0-rc2
export PATH=$LEAN_SYSROOT/bin:$PATH
export LEAN_BIN=$LEAN_SYSROOT/bin
export SC="$HOME/Library/Application Support/Claude/scratch-workspaces/89a9be20-b4b8-42c2-8a40-7d758da2e110/6a5c024b-bce8-444d-901a-045dff1a675d/scratch-2026-12-02-f87db4/splitcheck"
export FT="$SC/frugal-term"
export FR="$FT/.lake/build/bin/frugal"
# generated inputs and outputs: the session scratchpad (wiped at restart: nothing to keep goes there)
export P=${FRUGAL_SCRATCH:-/private/tmp/claude-501/-Users-mikaelbashir-Library-Application-Support-Claude-scratch-workspaces-89a9be20-b4b8-42c2-8a40-7d758da2e110-6a5c024b-bce8-444d-901a-045dff1a675d-scratch-2026-12-02-f87db4/8848001e-595f-4dd5-821e-2066ed50436c/scratchpad}
export W=$P/term
