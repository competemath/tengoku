# SCF=<frugal folder> zsh chain_files.zsh <dir> <files> <commands> [VAR=v ...]: a chain of files whose every line is a
# custom command (the shape of the stepped copy of `compute 22`), compiled by driver.py with a project index

. "$SCF/tests/env.sh"; FRB="$SCF/.lake/build/bin/frugal"; D=$1; N=$2; C=$3; shift 3
rm -rf "${D:?}"; mkdir -p $D/Q
print 'macro "piece " n:ident " := " t:term : command => `(theorem $n : $t = $t := rfl)' > $D/Q/M.lean
for i in $(seq 1 $N); do p=$((i-1)); { [ $i = 1 ] && print "import Q.M" || print "import Q.P$p"; for c in $(seq 1 $C); do print "piece q_${i}_$c := ($i + $c : Nat)"; done; } > $D/Q/P$i.lean; done
s=$(date +%s); cd $D
for m in M $(seq -f 'P%g' 1 $N); do
 env LEAN_PATH=$D:$LEAN_SYSROOT/lib/lean FRUGAL_ROLL=1 FRUGAL_PRUNE=1 FRUGAL_TERM_BYTES=2000 FRUGAL_LAZY_BYTES=2000 FRUGAL_MAX_MB=2500 FRUGAL_PROJECT_DB=$D/p.sqlite FRUGAL_PROCS_LOG=$D/procs.jsonl "$@" python3 "$SCF/driver.py" $FRB Q/$m.lean -o Q/$m.olean --module Q.$m > $m.log 2>&1 || { print FAIL $m; tail -3 $m.log; exit 1; }
done
print "$D: $(( $(date +%s)-s )) s, processes $(wc -l < procs.jsonl), oleans $(find . -name '*.olean' | wc -l), whole $(grep -c '"whole"' procs.jsonl) fallback $(grep -c '"fallback"' procs.jsonl)"
lean --run "$SCF/tests/RollDump.lean" $D Q.P$N 2>&1 | grep -v '^entries' | shasum
for m in P1 P2 P$N; do lean --run "$SCF/tests/RollDump.lean" $D Q.$m 2>&1 | grep -v '^entries' | wc -l; done
