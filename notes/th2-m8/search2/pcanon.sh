#!/bin/bash
# pcanon.sh TAG n BIN  -- canonicalise out/TAG_w*.txt one file at a time (nice'd), merge into out/TAG.canon
# (sequential so that it never adds more than one process to the running searches)
cd "$(dirname "$0")"
TAG=$1; n=$2; BIN=$3
for f in out/${TAG}_w*.txt; do
  while [ $(ps -eo comm= | grep -cE "^t[0-9p]+_z[124]$") -ge 10 ]; do sleep 2; done
  nice -n 19 ./$BIN canon -n $n -in $f -o ${f%.txt}.canon > ${f%.txt}.canonlog 2>&1
done
cat out/${TAG}_w*.canon | sort -u > out/$TAG.canon
echo "TAG=$TAG classes=$(wc -l < out/$TAG.canon)"
