#!/bin/bash
cd audit/
nice -n 19 timeout 2400 ./bin/brute 5 9 1 > out/brute_n5s9m1.txt 2> out/brute_n5s9m1.err; echo "exit $?" >> out/brute_n5s9m1.err
nice -n 19 timeout 3000 ./bin/brute 5 10 1 > out/brute_n5s10m1.txt 2> out/brute_n5s10m1.err; echo "exit $?" >> out/brute_n5s10m1.err
