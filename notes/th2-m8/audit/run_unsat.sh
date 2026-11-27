#!/bin/bash
# weakened rules must keep known-UNSAT cases UNSAT: n=6 s=12 (all ablations), n=7 s=15 (selected, split 10 ways sequentially)
cd audit/
mkdir -p out/unsat
while read -r name flags; do
  L=3; envs="X=1"
  for kv in $flags; do case $kv in L=*) L=${kv#L=};; *) envs="$envs $kv";; esac; done
  env $envs nice -n 19 timeout 1200 ./bin/th2audit 6 12 $L 0 1 -1 1 > out/unsat/${name}_n6s12.txt 2>/dev/null
  echo "$name n=6 s=12 exit=$? $(grep -m1 result out/unsat/${name}_n6s12.txt)"
done <<'CFG'
full
NOZ NOZ=1
NOD NOD=1
NOS NOS=1
NOP NOP=1
NOE NOE=1
NOT NOT=1
NOF NOF=1
NOG NOG=1
L0 L=0
L1 L=1
L2 L=2
BUMPp1 BUMP=1
BUMPZp1 BUMPZ=1
NOT_NOE_NOS NOT=1 NOE=1 NOS=1
CFG
