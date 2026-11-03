#!/bin/bash
# Times the original and the ports: minimum user time over N runs
# (default 3), the runs strictly one after another.

set -u
N=${1:-3}
T=build/time.out
for p in ${PROGRAMS:-orig reduce32 reduce64 straightpacked64 m/straight \
  m/straightpacked list32 sweep32}; do
  best=
  for i in $(seq $N); do
    if [ $p = orig ]; then
      /usr/bin/time -o $T -f '%U %e %M' build/orig \
        rsst/reduce/unavoidable.conf > /dev/null
    else
      /usr/bin/time -o $T -f '%U %e %M' build/$p
    fi
    r=$?
    if [ $r -ne 0 ]; then
      echo "$p: exit code $r"
      exit 1
    fi
    read user wall mem < $T
    echo "$p run $i: user $user s, wall $wall s, max RSS $mem KB"
    if [ -z "$best" ] || [ $(echo "$user < $best" | bc) -eq 1 ]; then
      best=$user
    fi
  done
  echo "$p: minimum user time $best s"
done
