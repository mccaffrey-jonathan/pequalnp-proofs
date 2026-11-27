#!/bin/bash
# remaining NOD Case-B ablations; start when at most 6 of my search processes run, then P=2
cd audit/
while [ $(ps -eo args | grep -E "^\./bin/(th2audit|brute|th2lift|th2liftaudit|rls) " | wc -l) -gt 6 ]; do sleep 10; done
./run_caseB_abl2.sh 2 NOD:3 NOD:4 NOD:5 NOD:6 NOD:7 NOD:8 NOD:9
