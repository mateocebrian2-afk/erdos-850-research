#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ ${1:-} != solo32 ]]; then bash verificar31.sh; fi
mkdir -p .stage32
export LEAN_PATH=".:.stage28:.stage29:.stage30:.stage31:.stage32:${LEAN_PATH:-}"
compile() {
  local m=$1
  echo "Verificando $m"
  lean -j1 -s 65536 -o ".stage32/$m.olean" "$m.lean" >".stage32/$m.log" 2>&1
  cat ".stage32/$m.log"
  if grep -Eq 'sorryAx|error:' ".stage32/$m.log"; then return 1; fi
}
while read -r m; do
  if [[ $m == TurboCheck032 ]]; then
    pids=()
    for g in 0 1 2 3 4; do
      compile "TurboCheck${g}32" &
      pids+=("$!")
    done
    for pid in "${pids[@]}"; do wait "$pid"; done
  elif [[ $m == TurboCheck[1-4]32 ]]; then
    continue
  else
    compile "$m"
  fi
done < orden32.txt
python3 exact32.py
