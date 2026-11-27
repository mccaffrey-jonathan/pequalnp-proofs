#!/bin/bash
# re-run Case B (pair budget 4) from source-compiled binary, same split as the original (10 workers, depth 7)
cd audit/
P=${1:-3}
mkdir -p out/caseB
seq 0 9 | xargs -P $P -I{} sh -c 'nice -n 19 ./bin/th2dfs11 8 18 3 {} 10 7 1 6=14 > out/caseB/w{}.log 2> out/caseB/w{}.err'
grep -h result out/caseB/w*.log > out/caseB/summary.txt
