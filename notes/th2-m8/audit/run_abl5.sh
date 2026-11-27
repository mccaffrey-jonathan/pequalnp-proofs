#!/bin/bash
# n=4,5 ablations: all-solutions at s=M(n) (class comparison) and UNSAT checks at s=M(n)-1
cd audit/
mkdir -p out/abl5
while read -r name flags; do
  L=3; envs="X=1"
  for kv in $flags; do case $kv in L=*) L=${kv#L=};; *) envs="$envs $kv";; esac; done
  for ns in "4 7" "4 6" "5 10" "5 9"; do
    set -- $ns
    env $envs nice -n 19 timeout 900 ./bin/th2audit $1 $2 $L 0 1 -1 100000000000 > out/abl5/${name}_n$1s$2.txt 2>/dev/null
    echo "$name n=$1 s=$2 exit=$? $(grep -m1 result out/abl5/${name}_n$1s$2.txt)"
  done
done <<'CFG'
full
NOZ NOZ=1
NOD NOD=1
NOS NOS=1
NOP NOP=1
NOE NOE=1
L0 L=0
NOT NOT=1
NOF NOF=1
NOG NOG=1
PRUNEOFF L=0 NOZ=1 NOD=1 NOS=1 NOP=1 NOE=1
PRUNEOFF_NOT L=0 NOZ=1 NOD=1 NOS=1 NOP=1 NOE=1 NOT=1
BUMPm1 BUMP=-1
BUMPp1 BUMP=1
BUMPp2 BUMP=2
CFG
