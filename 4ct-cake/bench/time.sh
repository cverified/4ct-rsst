#!/bin/sh
# User time and maximum resident set size of each variant (minimum of 3
# runs, one after another).
# Usage: time.sh [n [variant...]]
n=${1:-20000}
[ $# -gt 0 ] && shift
vs=${*:-poly mlton ocaml ocamlfast cake cakeopt}
for v in $vs; do
  case $v in interp-*) b=$v ;; *) b=bench-$v ;; esac
  best=
  for i in 1 2 3; do
    out=$( { /usr/bin/time -f '%U %M' build/$b $n >/dev/null; } 2>&1 ) ||
      { echo "$v: failed"; exit 1; }
    set -- $out
    if [ -z "$best" ] || [ $(echo "$1 < $best" | bc) = 1 ]; then
      best=$1; mem=$2
    fi
  done
  printf '%-16s %8.2f s %8.3f ms/round %8d KB\n' $v $best \
    $(echo "1000 * $best / $n" | bc -l) $mem
done
