#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/lean"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}

if command -v sha256sum >/dev/null; then
  sha256sum -c specs.sha256
else
  shasum -a 256 -c specs.sha256
fi
if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then
  modules=$(find . -name .lake -prune -o -name '*.lean' -exec awk '/^import Mathlib/ {print $2}' {} + | sort -u)
  lake exe cache get $modules
fi
lake build
for target in 356 402 137; do
  lake env lean "Statement${target}.lean"
  lake env lean "AxiomAudit${target}.lean"
done

checker=$(elan which leanchecker 2>/dev/null || command -v leanchecker || true)
if [[ -n "$checker" ]]; then
  for root in WOWII356 Statement356 WOWII402 Statement402 WOWII137 Statement137; do
    lake env "$checker" -v "$root"
  done
  echo "leanchecker passed"
else
  echo "leanchecker unavailable. Kernel replay skipped." >&2
fi
