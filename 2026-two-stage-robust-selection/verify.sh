#!/usr/bin/env bash
set -euo pipefail
if [[ -n ${ARO_LEAN_LAKE_DIR:-} ]]; then
  cache=$(cd "$ARO_LEAN_LAKE_DIR/packages" && pwd -P)
fi
cd "$(dirname "$0")/lean"
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT ELAN_TOOLCHAIN
if command -v sha256sum >/dev/null; then
  sha256sum -c specs.sha256
else
  shasum -a 256 -c specs.sha256
fi
python3.12 -I -S -B -c 'import sys; assert sys.version_info[:2] == (3, 12)'

# Never hand an external package directory to Lake: it may update its checkout.
# Stage a private copy once, including the pinned Git metadata and compiled oleans.
if [[ -n ${cache:-} ]]; then
  export GIT_ALLOW_PROTOCOL='' LAKE_NO_CACHE=true
  if [[ ! -d .lake/packages ]]; then
    mkdir -p .lake
    staging=$(mktemp -d .lake/hydrate.XXXXXXXX)
    echo 'Copying dependency cache (read-only source) ...'
    cp -a "$cache" "$staging/packages"
    mv "$staging/packages" .lake/packages
    rmdir "$staging"
  fi
  [[ ! -L .lake/packages && -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Topology/Sion.olean ]] || {
    echo 'Expected a hydrated private Mathlib cache.' >&2; exit 1;
  }
elif [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Topology/Sion.olean ]]; then
  modules=$(awk '/^import Mathlib\./ {print $2}' OPR14/*.lean | sort -u)
  lake exe cache get $modules
fi
lake --no-cache --wfail build
lake env lean -DwarningAsError=true Statement.lean
lake env lean -DwarningAsError=true AxiomAudit.lean
# Includes leanchecker -v OPR14 Statement, the full inventory and calibrated mutants.
lake env python3.12 -I -S -B check.py
cd ..
python3.12 -I -S -B numerical_check.py
