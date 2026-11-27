#!/bin/bash
# Case B at n=8 s=18 with single rules switched off (weaker search): must stay UNSAT
cd audit/
P=${1:-2}; shift
mkdir -p out/caseB_abl
for f in "$@"; do for w in 0 1 2 3 4 5 6 7 8 9; do echo "$f $w"; done; done | \
  xargs -P $P -L 1 sh -c 'env $0=1 nice -n 19 timeout 3000 ./bin/th2audit 8 18 3 $1 10 7 1 6=14 > out/caseB_abl/$0_w$1.log 2>/dev/null; echo "$0 w$1 exit=$? $(grep -m1 result out/caseB_abl/$0_w$1.log)"'
