#!/bin/bash
# cascade6.sh BIN : validate the triple-level cascade at n=6 (residual caps 2/5 = B2a U B2b)
cd "$(dirname "$0")"; BIN=$1; M=0,0,1,4,7,10
nice -n 19 ./$BIN lift -t 3 -n 6 -s 13 -c 9 -M $M -fz -la -cap1 2 -cap 2:5 -print 0 -base out/full3.canon -o out/c6_B2a.raw 2>/dev/null | grep -E "lift:|total|RESULT"
nice -n 19 ./$BIN direct -n 6 -s 13 -M $M -D 5 -fz -la -cap1 2 -cap 2:5 -cap 3:8 -print 0 -o out/c6_B2b.raw | grep -E "total|RESULT"
./$BIN canon -n 6 -in out/c6_B2a.raw -o out/c6_B2a.canon; ./$BIN canon -n 6 -in out/c6_B2b.raw -o out/c6_B2b.canon
sort -u out/c6_B2a.canon out/c6_B2b.canon > out/c6_B2.canon
cmp -s out/c6_B2.canon <(sort out/resB6.canon) && echo "n=6 triple cascade: B2a U B2b == residual(2/5) OK ($(wc -l < out/c6_B2.canon) classes)" || echo "n=6 triple cascade MISMATCH"
