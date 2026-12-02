#!/bin/zsh
# Rebuilds the tools and reruns the demonstrations.  ./demo.sh [path/to/gen.py]
# Everything generated goes to ./work (delete it afterwards: about 1 GB).
set -e
cd ${0:a:h}
G=$PWD
export PATH=$HOME/.elan/bin:$PATH
GEN=${1:-"$HOME/Library/Application Support/Claude/scratch-workspaces/89a9be20-b4b8-42c2-8a40-7d758da2e110/6a5c024b-bce8-444d-901a-045dff1a675d/scratch-2026-12-02-f87db4/splitcheck/stress/gen.py"}
W=$G/work; mkdir -p $W/build $W/in
(cd tools && lake build 2>&1 | tail -1)
lean -o $W/build/CutTool.olean cut/CutTool.lean
LEAN_PATH=$W/build lean -o $W/build/CutAuto.olean cut/CutAuto.lean
export CUT_BUILD=$W/build
python3 "$GEN" bigproof 10000 $W/in/b10k > /dev/null
python3 cut/genv.py have 2000 $W/in/have_2000.lean
python3 cut/genv.py have 8000 $W/in/have_8000.lean
python3 cut/gen_branch.py 300 $W/in/Branch.lean
BIG=$W/in/b10k/Stress/Big.lean
T=tools/t.sh; export LINES_OUT=3

echo "##### baselines (uncut)"
$T "bigproof 1e4, lean only"            lean $BIG
$T "bigproof 1e4, lean -o -i (as lake)" lean -o $W/in/big.olean -i $W/in/big.ilean $BIG
$T "have chain 2000" lean $W/in/have_2000.lean
$T "have chain 8000" lean $W/in/have_8000.lean
$T "branching script" lean $W/in/Branch.lean

echo "##### term cut, proof only, separate modules"
python3 cut/cutsplit.py term $BIG $W B10k --max 20000 && python3 cut/runplan.py $W B10k --check Stress.bigproof --quiet
echo "##### term cut, statement + proof, one module (snapshot)"
python3 cut/cutsplit.py term $BIG $W SB10kT --max 20000 --snap --stmt && python3 cut/runplan.py $W SB10kT --check Stress.bigproof --quiet --ilean
lean --run tools/SameType.lean $W/in/big.olean $W/build/SB10kT/Final.olean Stress.bigproof
echo "##### tactic cut: have chains"
python3 cut/cutsplit.py tactic $W/in/have_2000.lean $W SH2k --chunk 200 --snap && python3 cut/runplan.py $W SH2k --check big --quiet --ilean
python3 cut/cutsplit.py tactic $W/in/have_8000.lean $W SH8k --chunk 500 --snap && python3 cut/runplan.py $W SH8k --check big --quiet --ilean
echo "##### tactic cut: branching script with bullets"
python3 cut/cutsplit.py tactic $W/in/Branch.lean $W SBr --chunk 100 --bullet 50 --snap && python3 cut/runplan.py $W SBr --check Br.br --quiet --ilean
echo "##### independent replay of the final modules through the kernel (leanchecker <module>; never run it without a module)"
for m in SB10kT.Final SH8k.Final SBr.Final; do LEAN_PATH=$W/build $T "leanchecker $m" leanchecker $m; done
echo "##### cut driven from outside, source unmodified"
python3 cut/autocut.py $BIG $W/auto Stress.bigproof --max 20000
echo "##### text-level candidates, no parsing"
python3 cut/textscan.py $BIG --min 2000 --max 20000 | cut -c1-260
echo "##### what breaks (one file per case; errors are the expected outcome for some)"
for f in cut/tests/cases/*.lean; do
  echo "--- ${f:t:r}: $(LEAN_PATH=$W/build lean -Dlinter.unusedVariables=false $f 2>&1 | grep -E 'error|axioms|identical' | sed -E 's#^.*/cases/##' | cut -c1-150 | head -3 | tr '\n' '|')"
done
echo "--- private names / open / local notation in ANOTHER module:"
mkdir -p $W/build/Priv; cp -r cut/tests/private_scope $W/Priv
for f in Skel P0 P1 P1b P2; do echo "    $f: $(cd $W && LEAN_PATH=$W/build lean -o build/Priv/$f.olean Priv/$f.lean 2>&1 | grep -E 'error' | sed -E 's#^.*Priv/##' | head -1 | cut -c1-120)"; done
