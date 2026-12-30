#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ ${1:-} != solo30 ]]; then bash verificar29.sh; fi
mkdir -p .stage30
export LEAN_PATH=".:.stage28:.stage29:.stage30:${LEAN_PATH:-}"
while read -r m; do
  echo "Verificando $m"
  lean -j1 -s 65536 -o ".stage30/$m.olean" "$m.lean" 2>&1 | tee ".stage30/$m.log"
  if grep -Eq 'sorryAx|error:' ".stage30/$m.log"; then exit 1; fi
done < orden30.txt
