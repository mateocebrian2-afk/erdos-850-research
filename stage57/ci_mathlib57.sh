#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
ROOT="$PWD"
if [[ ! -d Residuo15_850 ]]; then unzip -q research-snapshots/2026-12-30-stage29/Residuo15_850_fuentes.zip -d "$ROOT"; fi
cd Residuo15_850
lake update
# Use the exact official mathlib cache for the pinned Lean/Mathlib version.
lake exe cache get
