#!/bin/bash
set -euo pipefail
# Extract the task and raw data archives first; stage59 needs its raw_retry59.zip.
for f in stream60 mask60 direct60; do g++ -O3 -std=c++17 "$f.cpp" -o "$f"; done
for i in $(seq 0 7); do ./stream60 3000000 1000000 <task$i.txt >round13_$i.csv & done
wait
for i in 0 1; do ./mask60 5000000 25000000 <maskpilot$i.txt >maskpilot_$i.csv & done
wait
python audit60.py
for i in $(seq 0 5); do ./direct60 30000000 <directtask$i.txt >direct_$i.csv & done
printf '9 8648640 120 3607 17\n' | ./direct60 5000000 >anomaly17.csv &
wait
for i in 0 1; do ./stream60 3000000 1000000 <task17_$i.txt >ref17_$i.csv & done
./direct60 10000000 <top17.txt >top17.csv &
wait
for i in $(seq 0 5); do ./direct60 10000000 <direct17task$i.txt >direct17_$i.csv & done
wait
for i in $(seq 0 7); do ./direct60 10000000 <direct17resttask$i.txt >direct17rest_$i.csv & done
wait
python audit_final60.py
for i in $(seq 0 5); do ./direct60 10000000 <proj19task$i.txt >proj19_$i.csv & done
wait
python audit_projection60.py
