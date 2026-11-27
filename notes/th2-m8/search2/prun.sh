#!/bin/bash
# prun.sh TAG W BIN ARGS...   -- run W nice'd workers of BIN with -W W -w i, wait, summarise
# Worker PIDs are written to out/TAG.pids (so they can be killed by exact PID).
cd "$(dirname "$0")"
TAG=$1; W=$2; BIN=$3; shift 3
mkdir -p out
: > out/$TAG.pids
start=$(date +%s.%N)
for ((i=0;i<W;i++)); do
  nice -n 19 ./$BIN "$@" -W $W -w $i -o out/${TAG}_w$i.txt > out/${TAG}_w$i.log 2> out/${TAG}_w$i.err &
  echo $! >> out/$TAG.pids
done
wait
end=$(date +%s.%N)
echo "TAG=$TAG workers=$W wall=$(echo "$end - $start" | bc)s"
grep -h "RESULT" out/${TAG}_w*.log | sort | uniq -c
awk '/^total nodes=/{split($2,a,"="); split($4,b,"="); n+=a[2]; s+=substr($4,index($4,"=")+1)} END{print "sum total nodes="n}' out/${TAG}_w*.log
grep -h "solutions(circuits)" out/${TAG}_w*.log | sed 's/.*solutions(circuits)=\([0-9]*\).*/\1/' | awk '{s+=$1} END{print "sum circuits="s}'
cat out/${TAG}_w*.txt 2>/dev/null | sort -u > out/${TAG}_raw.txt
echo "distinct raw value sets: $(wc -l < out/${TAG}_raw.txt)"
