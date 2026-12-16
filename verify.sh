#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
for pkg in \
  2026-pep-extragradient-dichotomy \
  2026-robust-aro-hierarchies \
  2026-star-convex-gd-lyapunov \
  2026-graph-conjectures-lean4; do
  echo "=== Checking $pkg ==="
  (cd "$pkg" && ./verify.sh && python3 numerical_check.py)
done
# This package runs its own isolated Python 3.12 numerical verifier.
echo '=== Checking 2026-two-stage-robust-selection ==='
(cd 2026-two-stage-robust-selection && ./verify.sh && python3.12 explorer/build.py --check)
python3 scripts/build_showcase_data.py --check
