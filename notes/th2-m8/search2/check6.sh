#!/bin/bash
# check6.sh -- canonicalise the full direct n=6 s=13 enumeration and compare with OPT(6)
cd "$(dirname "$0")"
waitslot(){ while [ $(ps -eo comm= | grep -cE "^t[0-9p]+_z[124]$") -ge 10 ]; do sleep 2; done; }
cat out/full6b_w*.txt | sort -u > out/full6b_raw.txt
waitslot; nice -n 19 ./t16_z1 canon -n 6 -in out/full6b_raw.txt -o out/full6b.canon
sort out/full6b.canon > out/full6b.sorted; sort out/opt6.canon > out/opt6.sorted
cmp -s out/full6b.sorted out/opt6.sorted && echo "XCHECK n=6: full direct enumeration == liftA6 U caseB6 ($(wc -l < out/full6b.canon) classes) OK" || echo "XCHECK n=6 MISMATCH"
