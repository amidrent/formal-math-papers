#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for paper in 2026-pep-extragradient-dichotomy 2026-robust-aro-hierarchies; do
  echo "Checking $paper"
  (cd "$paper" && ./verify.sh && python3 numerical_check.py)
done
