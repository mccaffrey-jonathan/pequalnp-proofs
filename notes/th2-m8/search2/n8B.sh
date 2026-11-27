#!/bin/bash
# n8B.sh -- n=8 lifts over the case-B classes of OPT(7) (single process each, waits for a slot)
cd "$(dirname "$0")"; M8=0,0,1,4,7,10,13,16
waitslot(){ while [ $(ps -eo comm= | grep -cE "^t[0-9p]+_z[124]$") -ge 10 ]; do sleep 2; done; }
waitslot; nice -n 19 ./t16_z4 lift -n 8 -s 18 -c 2 -M $M8 -fz -la -print 5 -base out/caseB7.canon -W 1 -w 0 -o out/L18B_8_w0.txt > out/L18B_8_w0.log 2> out/L18B_8_w0.err
waitslot; nice -n 19 ./t16_z4 lift -n 8 -s 19 -c 3 -M $M8 -fz -la -print 3 -first -base out/caseB7.canon -W 1 -w 0 -o out/L19B_8_w0.txt > out/L19B_8_w0.log 2> out/L19B_8_w0.err
./summ.sh L18B_8 1; grep -h "lift:" out/L18B_8_w0.log
./summ.sh L19B_8 1; grep -h "lift:" out/L19B_8_w0.log
