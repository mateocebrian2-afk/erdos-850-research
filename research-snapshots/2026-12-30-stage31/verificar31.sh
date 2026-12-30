#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ ${1:-} != solo31 ]]; then bash verificar30.sh; fi
mkdir -p .stage31
export LEAN_PATH=".:.stage28:.stage29:.stage30:.stage31:${LEAN_PATH:-}"
while read -r m; do
  echo "Verificando $m"
  lean -j1 -s 65536 -o ".stage31/$m.olean" "$m.lean" 2>&1 | tee ".stage31/$m.log"
  if grep -Eq 'sorryAx|error:' ".stage31/$m.log"; then exit 1; fi
done < orden31.txt
