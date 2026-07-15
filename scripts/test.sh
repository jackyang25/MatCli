#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROJECT_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$PROJECT_ROOT"

lake build
lake env lean --run Tests.lean

human_output="$(lake env lean --run VerifyMain.lean -- --example)"
[[ "$human_output" == *"PASS well_formed"* ]]
[[ "$human_output" == *"OK: checked 12 admissible states"* ]]

json_output="$(lake env lean --run VerifyMain.lean -- --example --json)"
[[ "$json_output" == *'"schemaVersion": "1.0"'* ]]
[[ "$json_output" == *'"status": "passed"'* ]]
