#!/bin/zsh
# run_term_cases.sh [case ...]   every tests/term_cases/*.lean (or the named ones), three ways:
#   off      FRUGAL_TERM_BYTES=0 FRUGAL_LAZY_BYTES=0 (the reference; what the merged front end does)
#   scopes   FRUGAL_TERM_BYTES=$TB            (default 30: nearly every term gets a scope)
#   lazy     FRUGAL_TERM_BYTES=$TB FRUGAL_LAZY_BYTES=$LB   (default 30: nearly every bracket is parsed lazily)
# and for each of the two: exit code and messages against the reference; every constant of the reference present
# with the identical type, non-theorems with the identical value (Inspect.lean); the axioms of every reference
# constant unchanged; leanchecker on the module.
# MORE_ENV="FRUGAL_MAX_COMMANDS=1" run_term_cases.sh   the same with a fresh process after every command.
here=${0:a:h}; . $here/env.sh
Wc=$W/term_cases; mkdir -p $Wc
TB=${TB:-30}; LB=${LB:-30}
for f in ${@:-$here/term_cases/*.lean}; do
  f=${f:a}; c=${f:t:r}; d=$Wc/$c; mkdir -p $d; cp $f $d/Case.lean; cd $d; rm -f *.olean*(N) *.log(N)
  echo "=== $c   [$(grep -m1 '^-- EXPECT' $f | cut -c12-)]"
  extra=$(grep -m1 '^-- ENV:' $f | cut -c9-)
  run() { # name, settings...
    local name=$1; shift; local rc=75
    while [ $rc -eq 75 ]; do env "$@" ${=extra} ${=MORE_ENV} $FR Case.lean -o $name.olean --module Case >> $name.log 2>&1; rc=$?; done
    echo $rc > $name.rc
  }
  run ref FRUGAL_TERM_BYTES=0 FRUGAL_LAZY_BYTES=0 FRUGAL_CUT_STEPS=0
  [ -f ref.olean ] && $here/axioms.sh ref.olean Case > ref.ax 2>&1
  for mode in scopes lazy; do
    if [ $mode = scopes ]; then run $mode FRUGAL_TERM_BYTES=$TB; else run $mode FRUGAL_TERM_BYTES=$TB FRUGAL_LAZY_BYTES=$LB; fi
    said=$(grep '^frugal: finished' $mode.log | tail -1 | sed -E 's/^frugal: finished, [0-9]+ commands, [0-9]+ process\(es\),? ?//')
    msgs=$(diff <(grep -v '^frugal:' ref.log) <(grep -v '^frugal:' $mode.log) > /dev/null && echo "messages identical" || echo "MESSAGES DIFFER")
    line="    $mode: exit $(cat $mode.rc) (reference $(cat ref.rc)); $msgs; ${said:-nothing done}"
    if [ -f $mode.olean ] && [ -f ref.olean ]; then
      ins=$($LEAN_BIN/lean --run $here/Inspect.lean $mode.olean ref.olean 2>&1)
      bad=$(echo "$ins" | grep -E "^(MISSING|DIFFERENT)|error" | head -4)
      echo "$ins" | grep -q "reference constants with identical" || bad="INSPECT DID NOT RUN: $(echo "$ins" | head -2)"
      same=$(echo "$ins" | grep "reference constants with identical" | sed -E 's/reference constants with identical kind, type and universe parameters: ([0-9]+ of [0-9]+); identical value too: ([0-9]+)/statements identical \1, values identical \2/')
      $here/axioms.sh $mode.olean Case > $mode.ax 2>&1
      ax=$(diff <(cat ref.ax) <(grep -F -f <(sed 's/: \[.*//; s/$/: [/' ref.ax) $mode.ax) > /dev/null && echo "axioms unchanged" || echo "AXIOMS DIFFER")
      mkdir -p .lc/lib && cp $mode.olean .lc/lib/Case.olean
      lc=$(cd .lc && LEAN_PATH=$PWD/lib $LEAN_BIN/leanchecker Case > /dev/null 2>&1 && echo "leanchecker accepts" || echo "LEANCHECKER REJECTS"); rm -r .lc
      echo "$line"; echo "        $same; $ax; $lc; $(echo "$ins" | grep '^constants:' | sed -E 's/constants: ([0-9]+) \(reference ([0-9]+)\).*/\1 constants (reference \2)/')"
      [ -n "$bad" ] && echo "$bad" | sed 's/^/        /'
    else
      echo "$line"
    fi
  done
done
