#!/bin/bash
# assemble7.sh BIN -- canonicalise case-B outputs (one process at a time), build OPT(7), check it
cd "$(dirname "$0")"; BIN=${1:-t15_z2}
waitslot(){ while [ $(ps -eo comm= | grep -cE "^t[0-9p]+_z[124]$") -ge 10 ]; do sleep 2; done; }
for TAG in B1_7 B2a7 B2b7; do
  for f in out/${TAG}_w*.txt; do waitslot; nice -n 19 ./$BIN canon -n 7 -in $f -o ${f%.txt}.canon > ${f%.txt}.canonlog 2>&1; done
done
cat out/B1_7_w*.canon | sort -u > out/B1_7.canon
cat out/B2a7_w*.canon | sort -u > out/B2a7.canon
cat out/B2b7_w*.canon | sort -u > out/B2b7.canon
sort -u out/B1_7.canon out/B2a7.canon out/B2b7.canon > out/caseB7.canon
sort -u out/liftA7.canon out/caseB7.canon > out/opt7.canon
echo "OPT(7) parts: A=$(wc -l < out/liftA7.canon) B1=$(wc -l < out/B1_7.canon) B2a=$(wc -l < out/B2a7.canon) B2b=$(wc -l < out/B2b7.canon) caseB=$(wc -l < out/caseB7.canon) union=$(wc -l < out/opt7.canon)"
for p in "liftA7 B1_7" "liftA7 B2a7" "liftA7 B2b7" "B1_7 B2a7" "B1_7 B2b7" "B2a7 B2b7"; do set -- $p; echo "overlap $1/$2: $(comm -12 <(sort out/$1.canon) <(sort out/$2.canon) | wc -l)"; done
for T in liftA7 B1_7 B2a7 B2b7; do echo "== profile $T"; waitslot; ./$BIN profile -n 7 -in out/$T.canon | awk '/maxZ1/{k=$2" "$3" "$4; c[k]+=$6} END{for(k in c) print "   ",k,c[k]}' | sort; done
