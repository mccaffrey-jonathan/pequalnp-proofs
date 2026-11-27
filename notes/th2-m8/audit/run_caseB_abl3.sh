#!/bin/bash
# start NOS Case-B ablations (P=3) once at most 5 of my search processes are running
cd audit/
while [ $(ps -eo args | grep -E "^\./bin/(th2audit|brute|th2lift|th2liftaudit|rls) " | wc -l) -gt 5 ]; do sleep 10; done
./run_caseB_abl2.sh 3 NOS:0 NOS:1 NOS:2 NOS:3 NOS:4 NOS:5 NOS:6 NOS:7 NOS:8 NOS:9
