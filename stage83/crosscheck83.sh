#!/usr/bin/env bash
# Independent diagnostic. Build everything in a private temporary directory.
set -euo pipefail
stage=$(cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cd "$build"
export LEAN_PATH="$build"
for name in Index83 Engine83 FieldData83 Sieve83; do
    cp "$stage/$name.lean" .
    lean -j2 -o "$name.olean" -c "$name.c" "$name.lean"
done
leanc -DLEAN_EXPORTING -O3 -shared -fPIC Index83.c FieldData83.c Engine83.c Sieve83.c -o libSieve83.so
cp "$stage/Trace.lean" .
lean --plugin=./libSieve83.so --run Trace.lean > fromLean.csv
cmp fromLean.csv "$stage/direct83.csv"
"${CXX:-c++}" -std=c++17 -O3 "$stage/direct83.cpp" -o direct83
./direct83 > fromCpp.csv
cmp fromLean.csv fromCpp.csv
cat fromLean.csv
echo 'PASS. All 18 row counts agree with the independent sixth-power enumeration.'
