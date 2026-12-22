#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-7}"
g++ -O3 -std=c++17 -fopenmp odd_pell.cpp -lgmpxx -lgmp -o "$tmp/odd_pell"
python3 odd_checks.py
python3 odd_controls.py "$tmp/odd_pell"
python3 odd_j_sieve.py
python3 odd_candidates.py 5000000 "$OMP_NUM_THREADS" > "$tmp/candidates"
"$tmp/odd_pell" 5000000 < "$tmp/candidates" 2>&1 > "$tmp/remaining"
python3 odd_finish.py 5000000 "$OMP_NUM_THREADS" < "$tmp/remaining"
