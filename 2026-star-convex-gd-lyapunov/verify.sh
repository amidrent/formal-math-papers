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
  # Retrieve only the Mathlib modules reachable from the local imports.
  modules=$(find . -name .lake -prune -o -name '*.lean' -exec awk '/^import Mathlib/ {print $2}' {} + | sort -u)
  lake exe cache get $modules
fi
lake build
lake env lean Statement.lean
lake env lean AxiomAudit.lean

checker=$(elan which leanchecker 2>/dev/null || command -v leanchecker || true)
if [[ -n "$checker" ]]; then
  # Replay every local module, including the model files and statement aliases.
  roots=$(awk '/^name = / && /"[A-Z]/ {gsub(/"/, "", $3); print $3}' lakefile.toml)
  lake env "$checker" -v $roots
  echo "leanchecker passed"
else
  echo "leanchecker unavailable. Kernel replay skipped." >&2
fi
