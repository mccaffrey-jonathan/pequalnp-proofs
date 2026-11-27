#!/bin/bash
# ablation runs at n=6, s=13 (all solutions); each in background; records PIDs
cd audit/
mkdir -p out/abl6
run() { name=$1; shift; ( env "$@" nice -n 19 timeout 2700 ./bin/th2audit 6 13 $L 0 1 -1 100000000000 > out/abl6/$name.txt 2> out/abl6/$name.err; echo "exit $?" >> out/abl6/$name.err ) & echo "$name $!" >> out/abl6/pids; }
: > out/abl6/pids
L=3 run full X=1
L=3 run NOZ NOZ=1
L=3 run NOD NOD=1
L=3 run NOS NOS=1
L=3 run NOE NOE=1
L=3 run NOP NOP=1
L=0 run L0 X=1
L=3 run NOT NOT=1
wait
