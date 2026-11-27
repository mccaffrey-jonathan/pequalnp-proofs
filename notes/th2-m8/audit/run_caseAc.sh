#!/bin/bash
# re-run the Case A second pass (7,635 S_6-canonical value sets), same 11-way split as the original
cd audit/
P=${1:-2}
mkdir -p out/caseAc
seq 0 10 | xargs -P $P -I{} sh -c 'nice -n 19 ./bin/th2lift 8 18 3 ../betT/logs/cvs_n6s13_direct.txt {} 11 > out/caseAc/w{}.log 2> out/caseAc/w{}.err'
grep -h "result=" out/caseAc/w*.log > out/caseAc/summary.txt
