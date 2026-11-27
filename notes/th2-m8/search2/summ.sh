#!/bin/bash
# summ.sh TAG W : summarise all W parts of TAG
cd "$(dirname "$0")"; TAG=$1; W=$2
n=$(ls out/${TAG}_w*.log 2>/dev/null | wc -l); r=$(grep -l RESULT out/${TAG}_w*.log 2>/dev/null | wc -l)
echo "TAG=$TAG logs=$n finished=$r of $W"
grep -h "RESULT" out/${TAG}_w*.log | sort | uniq -c
awk '/^total nodes=/{split($2,a,"="); n+=a[2]} END{print "sum total nodes="n}' out/${TAG}_w*.log
grep -h "solutions(circuits)" out/${TAG}_w*.log | sed 's/.*solutions(circuits)=\([0-9]*\).*/\1/' | awk '{s+=$1} END{print "sum circuits="s}'
awk '/^total nodes=/{t=$3; sub("time=","",t); sub("s","",t); t+=0; s+=t; if(t>m)m=t} END{print "sum worker time="s"s max="m"s"}' out/${TAG}_w*.log
