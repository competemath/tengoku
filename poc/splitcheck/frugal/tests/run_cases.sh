#!/bin/zsh
# run_cases.sh [case ...]   every tests/cases/*.lean (or the named ones) with a cut every 3 steps:
# what the front end said, then the same checks as check.sh against a build of the same file without cuts.
# MORE_ENV="FRUGAL_MAX_PIECES=1 FRUGAL_MAX_COMMANDS=1" run_cases.sh   the same with a fresh process after every
# command and every piece.
here=${0:a:h}; FR=$here/../.lake/build/bin/frugal
BIN=${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.0-rc2/bin}
W=$here/../work/cases; mkdir -p $W
steps=${CUT_STEPS:-3}
for f in ${@:-$here/cases/*.lean}; do
  c=${f:t:r}; d=$W/$c; mkdir -p $d; cp $f $d/Case.lean
  echo "=== $c   [$(grep -m1 '^-- EXPECT' $f | cut -c12-)]"
  EXTRA_ENV="$(grep -m1 '^-- ENV:' $f | cut -c9-) $MORE_ENV"
  (cd $d && rm -f *.olean*(N); FRUGAL_CUT_STEPS=0 $FR Case.lean -o ref.olean --module Case > ref.log 2>&1; echo $? > ref.rc
   FRUGAL_CUT_STEPS=$steps FRUGAL_CUT_MIN_REST=1 FRUGAL_CUT_LOG=1 env ${=EXTRA_ENV} $FR Case.lean -o cut.olean --module Case > cut.log 2>&1; rc=$?
   while [ $rc -eq 75 ]; do FRUGAL_CUT_STEPS=$steps FRUGAL_CUT_MIN_REST=1 FRUGAL_CUT_LOG=1 env ${=EXTRA_ENV} $FR Case.lean -o cut.olean --module Case >> cut.log 2>&1; rc=$?; done
   echo $rc > cut.rc)
  echo "    exit: cut $(cat $d/cut.rc), without cuts $(cat $d/ref.rc); cuts made $(grep -c '^frugal: cut ' $d/cut.log); $(grep -c '^frugal: piece .* failed' $d/cut.log) piece(s) failed"
  grep -E "^frugal: (piece .* failed|finished|paused)" $d/cut.log | sed 's/^/    /' | cut -c1-230
  grep -E "error" $d/cut.log | grep -v "^frugal" | sed 's/^/    stderr: /' | cut -c1-160 | head -3
  decls=$(grep -m1 '^-- CHECK:' $f | cut -c11-)
  if [ -f $d/cut.olean ] && [ -n "$decls" ]; then
    (cd $d && $here/check.sh cut.olean ref.olean Case ${=decls} 2>&1 | grep -vE "^---|new constants|imports equal|^constants:.*pieces: 0" | sed 's/^/    /' | cut -c1-200)
  fi
done
