#!/usr/bin/env bash
# Rebuild the certificates from the discovery search in a temporary directory.
# The result is checked, not assumed byte-identical to the supplied certificate.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
cp "$ROOT"/*.py "$TMP/"
cd "$TMP"
python3 valuation.py 301 1000 307 > valuation.jsonl
python3 strengthen.py 1009 > strengthened.jsonl
python3 kernel.py 2003 > kernel.jsonl
python3 finalize.py
python3 composite.py
mv expanded.jsonl certificates.jsonl
python3 verify.py
