#!/usr/bin/env bash
# lake env bash /path/to/stage77/verify77.sh /path/to/Residuo15_850 [--reuse]
# The optional --reuse only applies to dependencies from earlier stages.
set -euo pipefail
stage=$(cd "$(dirname "$0")" && pwd)
unset PYTHONOPTIMIZE
{
    python3 -B - "$stage" <<'PY'
from pathlib import Path
import subprocess, sys
stage = Path(sys.argv[1])
proof = subprocess.check_output([sys.executable, "-B", "makePlans77.py"], cwd=stage)
if proof != (stage / "Plans77.lean").read_bytes():
    sys.exit("Plans77.lean differs from makePlans77.py output.")
print(f"Plans77.lean matches byte for byte. {proof.count(b'theorem block')} rational plans checked.")
for group in ("six","medium","upper"):
    filename = f"Cases{group.title()}77.lean"
    source = subprocess.check_output([sys.executable,"-B","makeCases77.py",group],cwd=stage)
    if source != (stage / filename).read_bytes():
        sys.exit(filename+" differs from regenerated output.")
    print(f"{filename} matched. {source.count(b'by decide +kernel')} interval certificates.")
PY
    bash "$stage/../stage76/verify76.sh" --stage77 "$@"
} 2>&1 | tee "$stage/verification.log"
