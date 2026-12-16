#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for pkg in \
  2026-pep-extragradient-dichotomy \
  2026-robust-aro-hierarchies \
  2026-star-convex-gd-lyapunov \
  2026-graph-conjectures-lean4; do
  echo "=== Checking $pkg ==="
  (cd "$pkg" && ./verify.sh && python3 numerical_check.py)
done
