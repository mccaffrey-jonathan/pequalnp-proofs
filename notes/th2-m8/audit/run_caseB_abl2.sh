#!/bin/bash
# continuation of run_caseB_abl.sh with an explicit job list: args = P then "FLAG:w" items
cd audit/
P=$1; shift
for j in "$@"; do echo "${j%%:*} ${j##*:}"; done | \
  xargs -P $P -L 1 sh -c 'env $0=1 nice -n 19 timeout 3000 ./bin/th2audit 8 18 3 $1 10 7 1 6=14 > out/caseB_abl/$0_w$1.log 2>/dev/null; echo "$0 w$1 exit=$? $(grep -m1 result out/caseB_abl/$0_w$1.log)"'
