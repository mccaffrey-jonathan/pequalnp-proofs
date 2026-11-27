#!/bin/bash
# queue.sh MAXPROC TAG W BIN ARGS... -- run parts 0..W-1 of a split search, keeping the total
# number of running search processes (all th2 binaries t*_z*) <= MAXPROC. nice'd.
cd "$(dirname "$0")"
MAXP=$1; TAG=$2; W=$3; BIN=$4; shift 4
mkdir -p out; : > out/$TAG.pids
start=$(date +%s.%N)
for ((i=0;i<W;i++)); do
  while [ $(ps -eo comm= | grep -cE '^t[0-9p]+_z[124]$') -ge $MAXP ]; do sleep 3; done
  nice -n 19 ./$BIN "$@" -W $W -w $i -o out/${TAG}_w$i.txt > out/${TAG}_w$i.log 2> out/${TAG}_w$i.err &
  echo $! >> out/$TAG.pids
  sleep 0.5
done
wait
end=$(date +%s.%N)
echo "TAG=$TAG W=$W wall=$(echo "$end - $start" | bc)s"
./summ.sh $TAG $W
