#!/bin/bash
# case B: all pair restrictions have <= 4 collapses (M(6) overridden to 14 for pair budgets only)
cd search1/
NAME=v11_n8s18_caseB; NW=10
mkdir -p logs/$NAME
date +%s > logs/$NAME/start
for ((w=0; w<NW; w++)); do
  nice -n 19 ./th2dfs11 8 18 3 $w $NW 7 1 6=14 > logs/$NAME/w$w.log 2> logs/$NAME/w$w.err &
done
wait
date +%s > logs/$NAME/end
grep -h result logs/$NAME/w*.log > logs/$NAME/summary.txt
