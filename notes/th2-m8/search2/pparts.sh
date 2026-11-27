#!/bin/bash
# pparts.sh TAG W "w1 w2 ..." BIN ARGS...  -- run the given parts (of W) as nice'd workers, wait.
# PIDs appended to out/TAG.pids. Logs out/TAG_w<i>.{log,err,txt}.
cd "$(dirname "$0")"
TAG=$1; W=$2; WS=$3; BIN=$4; shift 4
mkdir -p out
start=$(date +%s.%N)
for i in $WS; do
  nice -n 19 ./$BIN "$@" -W $W -w $i -o out/${TAG}_w$i.txt > out/${TAG}_w$i.log 2> out/${TAG}_w$i.err &
  echo $! >> out/$TAG.pids
done
wait
end=$(date +%s.%N)
echo "TAG=$TAG parts=[$WS] of $W wall=$(echo "$end - $start" | bc)s"
