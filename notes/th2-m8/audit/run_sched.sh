#!/bin/bash
# launch remaining NOD Case-B ablation jobs whenever fewer than 8 of my search processes run
cd audit/
cnt() { ps -eo args | grep -E "^\./bin/(th2audit|brute|th2lift|th2liftaudit|rls|canon) " | wc -l; }
for w in 5 6 7 8 9; do
  while true; do
    a=$(cnt); sleep 2; b=$(cnt)
    [ $a -lt 8 ] && [ $b -lt 8 ] && break
    sleep 8
  done
  ( NOD=1 nice -n 19 timeout 3000 ./bin/th2audit 8 18 3 $w 10 7 1 6=14 > out/caseB_abl/NOD_w$w.log 2>/dev/null ) &
  sleep 3
done
wait
