#!/bin/bash
# watch.sh PGID: kill the process group PGID (an Isabelle build started
# with setsid, nothing else) when the machine's available memory drops
# below 700 MB; logs the group's resident memory to mem.log and ends when
# the group is gone.  (The export takes about 1.9 GB for poly and 1.4 GB
# for java.)
g=$1
while sleep 1; do
  r=$(ps -g "$g" -o rss= 2>/dev/null | awk '{s+=$1} END {print s+0}')
  m=$(awk '/MemAvailable/ {print $2}' /proc/meminfo)
  echo "$(date +%T) group $r avail $m" >> mem.log
  [ "$r" -eq 0 ] && exit 0
  if [ "$m" -lt 700000 ]; then
    kill -- -"$g"; echo KILLED >> mem.log; exit 1
  fi
done
