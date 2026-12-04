#!/bin/zsh
# slice_cases.sh   the small project in tests/slice_project compiled twice, file by file in import order: by the frugal
# front end in one plain process each (as roll_cases.sh; the real `lean` elaborates in parallel and names a few
# auxiliary proofs differently, see NOTEBOOK.md), and by the frugal front end through driver.py with sliced imports (FRUGAL_PROJECT_DB; see "Sliced imports"
# in Frugal.lean), a new process every command and windows of 2 commands. Every module's constants (name, kind,
# universe parameters, type, value, printed forms, declaration ranges) must be the same, or both compiles fail alike.
# WRONG=1: the driver copies into each slice what the base loads already and still marks it exact (a test of the
# safety net: the real import refuses the duplicates and the window runs again with the real imports).
. ${0:A:h}/env.sh
here=${0:A:h}; FRB="$SC/frugal/.lake/build/bin/frugal"; T=$P/slicecases; rm -rf ${T:?}; mkdir -p $T/ref/P $T/sl/P
mods=(A B C D E F G H I J K); bad=0
for m in $mods; do
  cp $here/slice_project/P/$m.lean $T/ref/P/; cp $here/slice_project/P/$m.lean $T/sl/P/
  (cd $T/ref && LEAN_PATH=$T/ref:$LEAN_SYSROOT/lib/lean $FRB P/$m.lean -o P/$m.olean --module P.$m > $m.log 2>&1; echo $? > $m.rc)
  (cd $T/sl && LEAN_PATH=$T/sl:$LEAN_SYSROOT/lib/lean FRUGAL_ROLL=1 FRUGAL_PRUNE=1 FRUGAL_WINDOW=${FRUGAL_WINDOW:-2} FRUGAL_MAX_COMMANDS=1 \
     FRUGAL_PROJECT_DB=$T/sl/project.sqlite FRUGAL_PROCS_LOG=$T/sl/procs.jsonl FRUGAL_MAX_PROCS=500 \
     FRUGAL_TEST_WRONG_SLICE=${WRONG:-0} python3 $SC/frugal/driver.py $FRB P/$m.lean -o P/$m.olean --module P.$m > $m.log 2>&1; echo $? > $m.rc)
  if [ -f $T/ref/P/$m.olean ] && [ -f $T/sl/P/$m.olean ]; then
    lean --run $here/RollDump.lean $T/ref P.$m 2>&1 | grep -v '^entries' > $T/$m.ref.dump
    lean --run $here/RollDump.lean $T/sl P.$m 2>&1 | grep -v '^entries' > $T/$m.sl.dump
    if [ ! -s $T/$m.ref.dump ] || grep -q 'error' $T/$m.ref.dump $T/$m.sl.dump; then same="DUMP FAILED"; bad=1
    elif diff -q $T/$m.ref.dump $T/$m.sl.dump >/dev/null; then same="SAME ($(wc -l < $T/$m.ref.dump | tr -d ' ') constants)"; else same="DIFFERENT"; bad=1; fi
  elif [ "$(cat $T/ref/$m.rc)" = "$(cat $T/sl/$m.rc)" ]; then same="both fail alike"
  else same="EXIT DIFFERS (ref $(cat $T/ref/$m.rc), sliced $(cat $T/sl/$m.rc))"; bad=1; fi
  info=$(python3 -c "
import json
ps=[json.loads(l) for l in open('$T/sl/procs.jsonl') if '\"P/$m.olean\"' in l]
print('processes', len(ps), 'max modules loaded', max((p.get('modules_loaded', 0) for p in ps), default=0),
      'slice', max((p.get('sliced', 0) for p in ps), default=0), 'fallbacks', sum(1 for p in ps if p.get('fallback')),
      'global', next((p['module']['global'] for p in ps if 'module' in p), None))")
  printf "%-3s %-40s %s\n" $m "$same" "$info"
done
exit $bad
