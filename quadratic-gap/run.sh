#!/bin/sh
set -eu
export LC_ALL=C
python3 bounds.py 24 > bounds.log
python3 dual.py 24 > dual.log
g++ -O3 -std=c++17 -fopenmp scan.cpp -lgmpxx -lgmp -o scan
g++ -O3 -std=c++17 second.cpp -lgmpxx -lgmp -o second
OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}" ./scan > scan.log 2> trace.unsorted
sort trace.unsorted > trace.log
rm trace.unsorted
./second 24 caps.txt > second.log
sha256sum caps.txt lattices.jsonl > generated.sha256
cat bounds.log dual.log scan.log second.log generated.sha256
