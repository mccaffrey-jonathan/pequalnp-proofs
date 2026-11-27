#!/bin/bash
# jobq.sh MAXPROC JOBFILE -- each line: TAG W i BIN ARGS...  ; runs part i of W (nice'd),
# keeping the number of running search processes (t*_z*) <= MAXPROC. PIDs -> out/TAG.pids
cd "$(dirname "$0")"; MAXP=$1; JF=$2; mkdir -p out
while read -r TAG W i BIN ARGS; do
  [ -z "$TAG" ] && continue
  while [ $(ps -eo comm= | grep -cE '^t[0-9p]+_z[124]$') -ge $MAXP ]; do sleep 2; done
  nice -n 19 ./$BIN $ARGS -W $W -w $i -o out/${TAG}_w$i.txt > out/${TAG}_w$i.log 2> out/${TAG}_w$i.err &
  echo $! >> out/$TAG.pids
  sleep 1
done < "$JF"
wait
echo "jobq $JF done $(date)"
