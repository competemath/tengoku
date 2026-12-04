#!/bin/zsh
# roll_cases.sh [case ...]   every tests/cases/*.lean compiled twice by the frugal front end: plainly, and as a
# chain of parts with a fresh process after every command (FRUGAL_ROLL=1 FRUGAL_MAX_COMMANDS=1), with and without
# tactic-script cuts. The two must add exactly the same constants (RollDump.lean: name, kind, universe parameters,
# type and value). Per-module bookkeeping entries (one per compiled file) are left out of the comparison.
here=${0:a:h}; . $here/env.sh
FRB="$SC/frugal/.lake/build/bin/frugal"; T=$P/rollcases; rm -rf $T; mkdir -p $T
bad=0
for steps in 0 3; do
for f in ${@:-$here/cases/*.lean}; do
  c=${f:t:r}; d=$T/$c-$steps; mkdir -p $d/ref $d/roll; cp $f $d/Case.lean
  EXTRA="$(grep -m1 '^-- ENV:' $f | cut -c9-)"
  (cd $d/ref && env FRUGAL_CUT_STEPS=$steps FRUGAL_CUT_MIN_REST=1 ${=EXTRA} $FRB ../Case.lean -o Case.olean --module Case > log 2>&1; echo $? > rc)
  (cd $d/roll && rc=75; i=0; while [ $rc = 75 ] && [ $i -lt 400 ]; do env FRUGAL_CUT_STEPS=$steps FRUGAL_CUT_MIN_REST=1 ${=EXTRA} FRUGAL_ROLL=1 FRUGAL_MAX_COMMANDS=1 FRUGAL_MAX_PIECES=1 FRUGAL_STATE=st $FRB ../Case.lean -o Case.olean --module Case >> log 2>&1; rc=$?; i=$((i+1)); done; echo $rc > rc; echo $i > n)
  parts=$(ls $d/roll/Case/_frugal 2>/dev/null | wc -l | tr -d ' '); snaps=$(grep -E "^frugal: paused after [0-9]+ commands" $d/roll/log | grep -vc ", part ")
  if [ -f $d/ref/Case.olean ] && [ -f $d/roll/Case.olean ]; then
    lean --run $here/RollDump.lean $d/ref Case 2>&1 | grep -v '^entries' > $d/ref.dump; lean --run $here/RollDump.lean $d/roll Case 2>&1 | grep -v '^entries' > $d/roll.dump
    if diff -q $d/ref.dump $d/roll.dump >/dev/null; then same="SAME ($(wc -l < $d/ref.dump | tr -d ' ') constants)"; else same="DIFFERENT"; bad=1; fi
  elif [ "$(cat $d/ref/rc)" = "$(cat $d/roll/rc)" ]; then same="both fail alike (rc $(cat $d/ref/rc))"
  else same="EXIT DIFFERS"; bad=1; fi
  printf "%-36s cuts=%s processes %3s parts %3s snapshots %s  %s\n" $c $steps $(cat $d/roll/n) $parts $snaps "$same"
done; done
exit $bad
