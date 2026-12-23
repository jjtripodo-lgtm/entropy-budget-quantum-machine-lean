#!/usr/bin/env bash
set -euo pipefail
: "${LEAN_BIN:?provide pinned Lean 4.36.0 executable}"
: "${PINNED_MATHLIB_LEAN_PATH:?provide pinned compiled dependency paths}"
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp:$PINNED_MATHLIB_LEAN_PATH"
"$LEAN_BIN" --trust=0 -DwarningAsError=true -j1 -o "$tmp/Solution.olean" Solution.lean
echo "Proof source replay completed; official protected Comparator separate."
