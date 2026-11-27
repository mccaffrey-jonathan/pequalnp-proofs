#!/bin/bash
# par.sh NAME NW n s maxlevel splitdepth [extra Mval overrides]
cd search1/
NAME=$1; NW=$2; N=$3; S=$4; L=$5; SD=$6; EXTRA=${7:-}
mkdir -p logs/$NAME
date +%s > logs/$NAME/start
for ((w=0; w<NW; w++)); do
  nice -n 19 ./th2dfs11 $N $S $L $w $NW $SD 1 $EXTRA > logs/$NAME/w$w.log 2> logs/$NAME/w$w.err &
done
wait
date +%s > logs/$NAME/end
grep -h result logs/$NAME/w*.log > logs/$NAME/summary.txt
