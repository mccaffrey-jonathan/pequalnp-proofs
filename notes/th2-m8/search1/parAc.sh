#!/bin/bash
# case A: some pair restriction has exactly 5 collapses -> lift every optimal T_2^6 value set
cd search1/
NAME=lift_n8s18_caseA_canon; NW=11
mkdir -p logs/$NAME
date +%s > logs/$NAME/start
for ((w=0; w<NW; w++)); do
  nice -n 19 ./th2lift 8 18 3 logs/cvs_n6s13_direct.txt $w $NW > logs/$NAME/w$w.log 2> logs/$NAME/w$w.err &
done
wait
date +%s > logs/$NAME/end
grep -h "result=" logs/$NAME/w*.log > logs/$NAME/summary.txt
