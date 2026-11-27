#!/bin/bash
# checks7.sh -- validity + brute-force canonical-form check of OPT(7) (one process at a time)
cd "$(dirname "$0")"
waitslot(){ while [ $(ps -eo comm= 2>/dev/null | grep -cE "^t[0-9p]+_z[124]$") -ge 10 ]; do sleep 2; done; }
waitslot; nice -n 19 ./t16_z2 checksets -n 7 -in out/caseB7.canon
waitslot; nice -n 19 ./t16_z2 checksets -n 7 -in out/liftA7.canon
