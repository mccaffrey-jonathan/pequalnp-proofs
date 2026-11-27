#!/bin/bash
# xcheck.sh n s M prevOptCanon BIN  -- recursive scheme check at n:
#   OPT(n) (direct full enumeration) == LiftA(OPT(n-1), c=3) U CaseB(n, cap1=2)
cd "$(dirname "$0")"; mkdir -p out
n=$1; s=$2; M=$3; PREV=$4; BIN=$5; D=${6:-5}
set -e
./$BIN direct -n $n -s $s -M $M -D $D -fz -print 0 -o out/full$n.raw | tail -3
./$BIN canon -n $n -in out/full$n.raw -o out/full$n.canon
./$BIN lift -n $n -s $s -c 3 -M $M -fz -print 0 -base $PREV -o out/liftA$n.raw | tail -4
./$BIN canon -n $n -in out/liftA$n.raw -o out/liftA$n.canon
./$BIN direct -n $n -s $s -M $M -D $D -fz -cap1 2 -print 0 -o out/caseB$n.raw | tail -3
./$BIN canon -n $n -in out/caseB$n.raw -o out/caseB$n.canon
sort -u out/liftA$n.canon out/caseB$n.canon > out/union$n.canon
echo "full: $(wc -l < out/full$n.canon)  liftA: $(wc -l < out/liftA$n.canon)  caseB: $(wc -l < out/caseB$n.canon)  union: $(wc -l < out/union$n.canon)  overlap(A,B): $(comm -12 <(sort out/liftA$n.canon) <(sort out/caseB$n.canon) | wc -l)"
if cmp -s <(sort out/full$n.canon) out/union$n.canon; then echo "XCHECK n=$n: union == full  OK"; else echo "XCHECK n=$n: MISMATCH"; fi
./$BIN profile -n $n -in out/full$n.canon | head -20
