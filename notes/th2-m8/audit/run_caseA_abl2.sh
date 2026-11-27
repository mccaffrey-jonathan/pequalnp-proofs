#!/bin/bash
# smaller weakened Case A samples (must stay UNSAT)
cd audit/
(NOZ=1 nice -n 19 timeout 2000 ./bin/th2liftaudit 8 18 3 ../betT/logs/cvs_n6s13_direct.txt 2 88 > out/caseA_abl/NOZ_w2of88.log 2> out/caseA_abl/NOZ_w2of88.err) &
(NOL2=1 NOF67=1 NOE=1 NOS=1 NOD=1 nice -n 19 timeout 2000 ./bin/th2liftaudit 8 18 3 ../betT/logs/valsets_n6s13.txt 5 352 > out/caseA_abl/symESD_main_w5of352.log 2> out/caseA_abl/symESD_main_w5of352.err) &
wait
