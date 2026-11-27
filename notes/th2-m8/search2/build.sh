#!/bin/bash
# build the three binaries (ZW = number of 64-bit words for the Z-subset bitmaps)
# usage: build.sh [prefix]   (default prefix th2)
cd "$(dirname "$0")"
P=${1:-th2}
for z in 1 2 4; do g++ -O3 -march=native -std=c++17 -Wno-format-overflow -DZW=$z -o ${P}_z$z th2search.cpp || exit 1; done
echo built $P
