#!/bin/zsh
# term_measure.sh [sizes for bigproof] -- [sizes for fanin]     default: 1000 10000 30000 100000 -- 1000 10000
# One enormous term: time and own memory with the term features off, with scopes, with scopes + lazy parsing;
# then every module written with them is loaded again and checked against the one written without.
# Output: tests/results/term_measure.txt (or $OUT). Inputs and outputs go to the scratchpad ($W).
here=${0:a:h}; . $here/env.sh
GEN="$SC/stress/gen.py"; TB=${TB:-2000}; LB=${LB:-2000}
big=(1000 10000 30000 100000); fan=(1000 10000)
if [ $# -gt 0 ]; then big=(); fan=(); tgt=big; for a in "$@"; do if [ "$a" = "--" ]; then tgt=fan; elif [ $tgt = big ]; then big+=($a); else fan+=($a); fi; done; fi
mkdir -p $W $here/results
R() { python3 $here/run.py "$@"; }
{
echo "## bigproof: one theorem, statement and proof a balanced tree of N leaves (thresholds: scopes $TB bytes, lazy $LB bytes)"
for n in $big; do
  d=$W/b$n; [ -d $d ] || python3 "$GEN" bigproof $n $d > /dev/null
  R "bigproof $n off" $d Stress/Big.lean off.olean Stress.Big
  R "bigproof $n scopes" $d Stress/Big.lean scopes.olean Stress.Big FRUGAL_TERM_BYTES=$TB
  R "bigproof $n scopes+lazy" $d Stress/Big.lean lazy.olean Stress.Big FRUGAL_TERM_BYTES=$TB FRUGAL_LAZY_BYTES=$LB
done
echo "## fanin: one theorem that uses N earlier theorems as leaves"
for n in $fan; do
  d=$W/f$n; [ -d $d ] || python3 "$GEN" fanin $n $d > /dev/null
  mkdir -p $d/lib/Stress
  for f in $d/Stress/W*.lean; do m=${f:t:r}; [ -f $d/lib/Stress/$m.olean ] || (cd $d && $FR Stress/$m.lean -o lib/Stress/$m.olean --module Stress.$m > /dev/null 2>&1); done
  R "fanin $n off" $d Stress/Fanin.lean off.olean Stress.Fanin LEAN_PATH=$d/lib
  R "fanin $n scopes" $d Stress/Fanin.lean scopes.olean Stress.Fanin LEAN_PATH=$d/lib FRUGAL_TERM_BYTES=$TB
  R "fanin $n scopes+lazy" $d Stress/Fanin.lean lazy.olean Stress.Fanin LEAN_PATH=$d/lib FRUGAL_TERM_BYTES=$TB FRUGAL_LAZY_BYTES=$LB
done
echo "## the written modules, loaded again (reference: the module written with the features off)"
for n in $big; do for o in scopes lazy; do
  echo "### bigproof $n, $o"; (cd $W/b$n && $here/check.sh $o.olean off.olean Stress.Big Stress.bigproof)
done; done
for n in $fan; do for o in scopes lazy; do
  echo "### fanin $n, $o"; (cd $W/f$n && EXTRA_LIB=$W/f$n/lib $here/check.sh $o.olean off.olean Stress.Fanin Stress.fanin)
done; done
} 2>&1 | sed "s#$W/##g; s#$HOME#~#g" | tee $here/results/${OUT:-term_measure.txt}
