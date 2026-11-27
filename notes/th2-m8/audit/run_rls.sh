#!/bin/bash
cd audit/
nice -n 19 ./bin/rls 6 13 120 11 200000 > out/rls_n6s13.txt 2> out/rls_n6s13.err
nice -n 19 ./bin/rls 8 19 600 12 200000 > out/rls_n8s19.txt 2> out/rls_n8s19.err
nice -n 19 ./bin/rls 8 18 600 13 1000 > out/rls_n8s18.txt 2> out/rls_n8s18.err
