#!/bin/bash
cd audit/
nice -n 19 ./bin/th2lift 8 18 3 ../betT/logs/valsets_n6s13.txt 0 11 > out/caseA/w0.log 2> out/caseA/w0.err
