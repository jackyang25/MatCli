#!/usr/bin/env bash
set -euo pipefail

# verify.sh — Build the kernel and run the invariant checks over a ruleset.
#
# Usage:
#   scripts/verify.sh                        # runs the bundled --example sample
#   scripts/verify.sh --rules R --incompat I --infeasible F [--exclusions E]
#
# Any arguments are forwarded verbatim to `matcli-verify`.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROJECT_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$PROJECT_ROOT"

echo "=== MatCli: build ==="
lake build

echo "=== MatCli: verify ==="
# Run through the Lean interpreter (works everywhere, including macOS setups
# where the native `lake exe` binary hits a dyld segment-flag error). App
# arguments go after `--` so Lean does not interpret them as its own flags.
if [ "$#" -eq 0 ]; then
  lake env lean --run VerifyMain.lean -- --example
else
  lake env lean --run VerifyMain.lean -- "$@"
fi

echo "=== done ==="
