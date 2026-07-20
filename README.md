# MatCli

MatCli is a Lean 4 package for mechanically verifying closed, finite rule
systems. It uses Lean 4.15 and Std only.

One `Verification.Bundle` contains the declared fact and action universe,
rules, fact exclusions, incompatibility pairs, and infeasibility conditions.
The pure `Verification.verify` function exhaustively checks that bundle and
returns one typed `Verification.Report`.

## What PASS Proves

For a bundle `bundle`, the package proves:

```lean
MatCli.Verification.Soundness.verify_iff_contract :
  (MatCli.Verification.verify bundle).passed = true ↔
    MatCli.Verification.ContractHolds bundle
```

`ContractHolds bundle` means:

- Every rule, incompatibility, infeasibility, and exclusion reference is
  declared.
- Every subset of declared facts that respects the exclusion groups is checked.
- No checked state derives an obligated/rejected or allowed/rejected conflict.
- No checked state obligates both actions in an incompatibility pair.
- No checked state obligates an action under a matching infeasibility condition.

This guarantee is universal over the finite domain declared by the bundle. The
checker does not sample premise sets and does not require a caller-supplied
coverage assumption.

A PASS is comprehensive for this contract. It does not establish the real-world
truth of input facts or constraint tables, policy completeness, rule
reachability, or requirements that have not been formalized.

## Package API

Pure library use needs one import:

```lean
import MatCli

let report := MatCli.Verification.verify bundle
```

The JSON and filesystem boundary is optional:

```lean
import MatCli.Artifacts

MatCli.Artifacts.loadBundle paths
-- IO (Except MatCli.Artifacts.LoadError MatCli.Artifacts.LoadedBundle)

MatCli.Artifacts.verifyLoaded loaded
-- MatCli.Artifacts.VerificationResult, with a report/bundle equality proof

MatCli.Artifacts.reportToJson result
```

Expected read, JSON syntax, schema, unsupported-version, and value-conversion
failures are returned as typed `LoadError` values. They do not cross this
boundary as exception text. Artifact schema `1.0` is enforced, as are nonempty,
unique rule IDs for reliable provenance.

## Report And Evidence

`Report` is the single executable result. It contains the four check statuses,
number of admissible states checked, total finding count, truncation status, and
up to 100 typed findings.

Findings include concrete evidence appropriate to the failure:

- undeclared value and input entry reference;
- admissible fact state and conflicting action;
- supporting rule IDs and source citations;
- incompatibility or infeasibility entry and its zero-based input index.

Artifact reports retain versions, notes, and file origins. Entry references
also contain a JSON Pointer-compatible path such as `/rules/2` or `/pairs/0`.
Consumers can route on stable finding codes and typed evidence without parsing
human messages. `findingCount` and `truncated` make output limiting explicit.

The evidence layer is checked too:

```lean
finding_sound               -- every returned finding describes a real violation
failed_has_finding          -- every failed report retains a finding
passed_iff_findings_empty   -- PASS and an empty finding list agree
```

## Build And Run

```bash
lake build
lake env lean --run VerifyMain.lean -- --example
scripts/test.sh
```

Expected output:

```text
PASS well_formed
PASS no_contradictory_verdicts
PASS no_incompatible_obligations
PASS ought_implies_can
OK: checked 12 admissible states (ruleset example v1.0).
```

Verify external artifacts:

```bash
lake env lean --run VerifyMain.lean -- \
  --rules rules.json \
  --incompat incompatible.json \
  --infeasible infeasible.json \
  --exclusions fact-exclusions.json
```

Add `--json` for the stable integration format:

```json
{
  "schemaVersion": "1.0",
  "status": "passed",
  "summary": {
    "statesChecked": 12,
    "findingCount": 0,
    "findingsReturned": 0,
    "truncated": false
  },
  "checks": {
    "wellFormed": { "passed": true },
    "noContradiction": { "passed": true },
    "noIncompatibleObligations": { "passed": true },
    "oughtImpliesCan": { "passed": true }
  },
  "findings": []
}
```

The `input` object contains retained artifact metadata. JSON error responses use
the same root shape with `status: "error"` and a typed `error.code`.

Exit codes are `0` for a verified contract, `1` for a safety failure, `2` for
invalid arguments, and `3` for load or structural-integrity failure.

`scripts/verify.sh` builds and invokes the same CLI. On macOS installations
where Lean's native executable has a dyld segment error, the `lean --run`
command above and the script remain usable.

## Structure

```text
MatCli.lean                         Pure package entry point
MatCli/
|-- Types/                          Facts, verdicts, rules, exclusions
|-- Derivation/                     Firing, specificity, derivation
|-- Verification/
|   |-- Contract.lean               Unified Prop-level contract
|   |-- Diagnostics.lean            Typed findings and evidence meaning
|   |-- Checker.lean                Exhaustive checker and Report
|   |-- Soundness.lean              Checker and contract proof
|   `-- DiagnosticSoundness.lean    Finding and report proofs
`-- Artifacts/
    |-- Schema.lean                 External JSON records
    |-- Bundle.lean                 Typed load and conversion boundary
    `-- Report.lean                 JSON and human projections

MatCli/Artifacts.lean               Optional adapter entry point
VerifyMain.lean                     Thin CLI
Tests.lean                          Artifact and report regression tests
```

Exhaustive verification checks up to `2^n` states for `n` declared facts before
exclusions remove invalid states. This favors a small, auditable verified
algorithm over unproved optimization.

See [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) for the proof model and
[docs/DOMAIN_INTEGRATION.md](docs/DOMAIN_INTEGRATION.md) for domain boundaries
and integration steps.
