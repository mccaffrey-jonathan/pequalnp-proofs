#!/bin/bash
# positive control: main DFS at n=8, s=19 (budgets for s=19: 3/6/9), single unsplit worker, first solution
cd audit/
echo $$ > out/pos19.pid
nice -n 19 timeout 2400 ./bin/th2dfs11 8 19 3 0 1 -1 1 > out/pos19_n8s19.log 2> out/pos19_n8s19.err
echo "exit $?" >> out/pos19_n8s19.log
