#!/usr/bin/env bash
# Independent trace of the intermediate counts in the exceptional-base run.
set -euo pipefail
stage=$(cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cp "$stage"/{AuxData84,FieldData84,Primes84,TraceAux}.lean "$build/"
cd "$build"
export LEAN_PATH="$build:${LEAN_PATH:-}"
lean -j2 -o FieldData84.olean FieldData84.lean
lean -j2 -o Primes84.olean Primes84.lean
lean -j2 -o AuxData84.olean -c AuxData84.c AuxData84.lean
leanc -DLEAN_EXPORTING -O3 -shared -fPIC AuxData84.c -o libAuxData84.so
lean --plugin=./libAuxData84.so --run TraceAux.lean > auxTrace.csv
diff -u "$stage/auxTrace.csv" auxTrace.csv
awk -F, '{a+=$2;b+=$3;c+=$4;d+=$5}END{print NR,"bases",a,b,c,d}' auxTrace.csv
