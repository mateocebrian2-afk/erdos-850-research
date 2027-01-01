#!/usr/bin/env bash
# Compare against both finite check logs, keeping generated data isolated.
# Set DIRECT=1 for literal sixth powers and native remainders.
set -euo pipefail
stage=$(cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cd "$build"
flags=(-std=c++17 -O3)
if [[ ${OPENMP:-1} == 1 ]]; then flags+=(-fopenmp); fi
if [[ ${DIRECT:-0} == 1 ]]; then flags+=(-DDIRECT); fi
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-4}
for src in period82 lift82; do
    "${CXX:-c++}" "${flags[@]}" "$stage/$src.cpp" -o "$src"
    "./$src" > "$src.log"
    cmp "$src.log" "$stage/$src.log"
    tail -n 1 "$src.log"
done
python3 - <<'PY'
from pathlib import Path
from hashlib import sha256
data = Path('period82.csv').read_bytes()
if sha256(data).hexdigest() != '08f324efa96093c473b1265d55f5da54f58885ed65b6503e3314730c44d6978d':
    raise SystemExit('CSV mismatch')
print('Reproduced 60996 surviving triples.')
PY
