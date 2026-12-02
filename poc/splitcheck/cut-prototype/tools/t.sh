#!/bin/zsh
# usage: t.sh <label> cmd args...  -> label, wall seconds, peak RSS MB, then first lines of output
label=$1; shift
tmp=$(dirname $0)/.t-$$.out
/usr/bin/time -l "$@" > $tmp 2>&1
wall=$(grep -E '^ +[0-9.]+ real ' $tmp | awk '{print $1}')
rss=$(grep 'maximum resident set size' $tmp | awk '{printf "%.0f", $1/1048576}')
echo "== $label wall=${wall}s rss=${rss}MB"
grep -vE ' real |maximum resident|page reclaims|page faults|swaps|block (in|out)put|messages (sent|received)|signals received|context switches|instructions retired|cycles elapsed|peak memory footprint|average (shared|unshared)' $tmp | grep -v "^$" | head -n ${LINES_OUT:-20} || true
rm -f $tmp
