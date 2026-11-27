#!/bin/bash
# weakened Case A on samples of the 7,635 canonical value sets (worker k of 22): must stay UNSAT
cd audit/
(NOL2=1 NOF67=1 NOE=1 NOS=1 nice -n 19 timeout 3000 ./bin/th2liftaudit 8 18 3 ../betT/logs/cvs_n6s13_direct.txt 0 22 > out/caseA_abl/symE_S_w0of22.log 2> out/caseA_abl/symE_S_w0of22.err) &
(NOD=1 nice -n 19 timeout 3000 ./bin/th2liftaudit 8 18 3 ../betT/logs/cvs_n6s13_direct.txt 1 22 > out/caseA_abl/NOD_w1of22.log 2> out/caseA_abl/NOD_w1of22.err) &
wait
