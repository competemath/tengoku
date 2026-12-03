#!/bin/zsh
# measure.sh   the flat `have` chain at 2,000 / 8,000 / 16,000 / 32,000 steps: without cuts, with cuts, with pauses;
# then every written module is loaded again and checked. Output: tests/results/measure.txt
here=${0:a:h}; . $here/env.sh; cd $here/..
GEN=${GEN:-"$HOME/Library/Application Support/Claude/scratch-workspaces/89a9be20-b4b8-42c2-8a40-7d758da2e110/6a5c024b-bce8-444d-901a-045dff1a675d/scratch-2026-12-02-f87db4/splitcheck/stress/gen.py"}
BIN=${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.0-rc2/bin}
mkdir -p work tests/results
R() { python3 tests/run.py "$@"; }
{
echo "## time and memory (one line per build; 'own' = peak memory footprint, 'rss' includes mapped files)"
for n in 2000 8000 16000 32000; do
  [ -d work/h$n ] || python3 "$GEN" haves $n work/h$n > /dev/null
  # statement-only reference (same statement, one-line proof), compiled by stock lean: for the statement comparison
  printf 'namespace Stress\ntheorem haves : (0 : Nat) ≤ %d := Nat.zero_le _\nend Stress\n' $n > work/h$n/Stmt.lean
  (cd work/h$n && $BIN/lean -o stmt.olean Stmt.lean)
  [ $n -le 16000 ] && R "$n steps, no cut" work/h$n Stress/Haves.lean nocut.olean Stress.Haves FRUGAL_CUT_STEPS=0
  R "$n steps, cut every 1000" work/h$n Stress/Haves.lean cut1000.olean Stress.Haves FRUGAL_CUT_STEPS=1000
  R "$n steps, cut every 2000" work/h$n Stress/Haves.lean cut2000.olean Stress.Haves FRUGAL_CUT_STEPS=2000
done
echo "## fresh process between pieces"
R "32000, 1000, 8 pieces/process" work/h32000 Stress/Haves.lean paused8.olean Stress.Haves FRUGAL_CUT_STEPS=1000 FRUGAL_MAX_PIECES=8
R "16000, 1000, 1 piece/process" work/h16000 Stress/Haves.lean paused1.olean Stress.Haves FRUGAL_CUT_STEPS=1000 FRUGAL_MAX_PIECES=1
echo "paused builds byte-identical to the unpaused cut builds: 32000: $(cmp -s work/h32000/paused8.olean work/h32000/cut1000.olean && echo yes || echo NO)   16000: $(cmp -s work/h16000/paused1.olean work/h16000/cut1000.olean && echo yes || echo NO)"
echo "## the written modules, loaded again"
for n in 2000 8000 16000 32000; do
  ref=work/h$n/nocut.olean; [ -f $ref ] || ref=work/h$n/stmt.olean
  for o in cut1000 cut2000; do
    echo "### $n steps, $o (reference: ${ref:t})"
    tests/check.sh work/h$n/$o.olean $ref Stress.Haves Stress.haves
  done
  echo "### $n steps: statement against the stock-compiled one-line-proof module"
  $BIN/lean --run tests/Inspect.lean work/h$n/cut1000.olean work/h$n/stmt.olean Stress.haves | grep "Stress.haves:"
done
} 2>&1 | tee tests/results/measure.txt
