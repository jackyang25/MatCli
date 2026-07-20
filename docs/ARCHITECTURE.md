# MatCli Architecture

MatCli verifies one closed, finite rule-system contract. The architecture has a
single semantic input, checker, result, and theorem. JSON and terminal concerns
remain outside the pure verification layer.

## Layer Model

| Layer | Responsibility | Side effects |
|---|---|---|
| `Types` | Facts, verdicts, traceable rules, fact exclusions | None |
| `Derivation` | Rule firing, specificity shadowing, derivability | None |
| `Verification.Contract` | Bundle, admissible states, complete proposition | None |
| `Verification.Diagnostics` | Typed findings and their Prop-level meaning | None |
| `Verification.Checker` | Exhaustive Bool checks and `Report` | None |
| `Verification.Soundness` | Coverage and checker-contract proof | None |
| `Verification.DiagnosticSoundness` | Finding and report proofs | None |
| `Artifacts` | JSON schema, typed loading, report projection | JSON and filesystem |
| `VerifyMain` | Argument handling, rendering, exit codes | Terminal |

Imports point inward through these layers. The CLI contains no verification
logic, and the pure package does not import JSON, `IO`, or filesystem APIs.

## Unified Contract

`Verification.Bundle Fact Action` is the sole semantic input:

```lean
structure Bundle where
  declaredFacts
  declaredActions
  rules
  constraints
  incompatibilities
  infeasibilities
```

Both executable checks and Prop definitions consume this same value. There is
no parallel Bool algebra, second constraint model, or conversion agreement
hypothesis.

`ContractHolds bundle` groups two responsibilities:

1. `WellFormed bundle` establishes referential integrity for every input table.
2. Every `bundle.Admissible facts` state satisfies `StateSafety bundle facts`.

`StateSafety` contains the three behavioral requirements:

- `NoContradictionAt`
- `NoIncompatibleObligationsAt`
- `OughtImpliesCanAt`

Fact exclusions are part of `Admissible`, so they define the quantified state
domain. They are not a fourth safety result. Incompatibility and infeasibility
entries are input assumptions evaluated by the corresponding safety property.
Lean checks their use and referential integrity; it cannot establish that those
domain declarations are true in the outside world.

## Verification Flow

```text
Bundle
  |-- Derivation semantics: Fires / Shadowed / Derive
  |
  `-- verify
        |-- enumerate every declared-fact subset
        |-- filter exclusion-invalid states
        |-- check structure and state safety
        `-- Report
              |-- passed = true  <->  ContractHolds
              `-- Finding       ->   DescribesViolation
```

`Report` is the only executable result. Its check fields, state count, findings,
total finding count, and truncation marker are computed in the same `verify`
call.

## Exhaustive Coverage

`Checker.allSubsets` enumerates every subset of `declaredFacts`.
`admissibleStates` filters those candidates with the executable exclusion
predicate.

The soundness proof establishes, rather than assumes, that:

- every finite state contained in the declared universe has a set-equivalent
  enumerated representative;
- exclusions, firing, shadowing, derivation, and infeasibility are preserved by
  set equivalence;
- the Bool exclusion predicate agrees with `FactConstraints.valid`;
- checking the canonical representatives proves the universal Prop statement.

Order and duplicate representations of a fact set therefore do not create a
coverage gap. Worst-case work remains `2^n` for `n` declared facts.

## Mechanical Guarantees

The main equivalence is:

```lean
theorem verify_iff_contract (bundle : Bundle Fact Action) :
  (verify bundle).passed = true ↔ ContractHolds bundle
```

The forward direction rules out false passes. The reverse direction rules out
false failures relative to the formal contract. No action-coverage,
fact-state-coverage, or Bool/Prop agreement premise is exposed to callers.

Diagnostics have a second proof chain:

```lean
theorem finding_sound :
  finding ∈ (verify bundle).findings →
    finding.DescribesViolation bundle

theorem failed_has_finding :
  (verify bundle).passed = false →
    (verify bundle).findings ≠ []

theorem passed_iff_findings_empty :
  (verify bundle).passed = true ↔
    (verify bundle).findings = []
```

A retained finding cannot be fabricated by the executable generator, and
status cannot silently diverge from the finding channel.

Findings are capped at 100 after all checks run. `findingCount` reports the
uncapped total and `truncated` explicitly reports omission. The cap affects
presentation volume, not verification coverage.

## Provenance And Integration

External artifacts enter through one typed boundary:

```lean
def Artifacts.loadBundle (paths : Paths) :
  IO (Except LoadError LoadedBundle)
```

Successful loading is followed by one bound result constructor:

```lean
def Artifacts.verifyLoaded (loaded : LoadedBundle) : VerificationResult
```

`VerificationResult.report_eq` proves that its report is exactly
`verify result.loaded.bundle`. JSON and human rendering consume this paired
result, so metadata and provenance cannot be attached to another bundle's
report accidentally.

`LoadError` separates read, JSON syntax, JSON schema, unsupported-version, and
artifact-value failures. It includes a stable code, artifact kind, optional
path, and display message. Expected bad input is data rather than an exception
contract. The loader accepts artifact schema `1.0` and rejects empty or
duplicate rule IDs so provenance references remain unambiguous.

Rules preserve their required external ID and optional source citation in the
semantic bundle. The loaded value also retains every artifact's version, notes,
and file origin. Finding evidence identifies table records by artifact kind,
zero-based index, and JSON Pointer-compatible path. This supports UI routing,
source links, audit logs, and localization without parsing message strings.

`Artifacts.reportToJson` emits schema version `1.0` with:

- overall status and all four named checks;
- state and finding counts plus truncation state;
- retained input metadata and origins;
- stable finding code, check, severity, message, and typed evidence.

Stable finding codes are:

| Code | Primary evidence |
|---|---|
| `undeclared_rule_fact` | Fact and rule reference |
| `undeclared_rule_action` | Action and rule reference |
| `undeclared_incompatibility_action` | Action, pair, entry reference |
| `undeclared_infeasibility_fact` | Fact, action, premises, entry reference |
| `undeclared_infeasibility_action` | Action, premises, entry reference |
| `undeclared_exclusion_fact` | Fact, group, entry reference |
| `contradictory_verdicts` | State, action, kind, supporting rules |
| `incompatible_obligations` | State, actions, pair, supporting rules |
| `infeasible_obligation` | State, action, premises, supporting rules |
| `*_failed` | Sound category-level fallback for a failed check |

Load error codes are `artifact_read_error`, `json_syntax_error`,
`json_schema_error`, `unsupported_artifact_version`, and
`artifact_value_error`. The CLI adds `invalid_arguments` and `internal_error`.
Consumers should branch on `schemaVersion`; a breaking report-shape change must
use a new version.

JSON encoding and human messages are projections of the typed result. They are
not part of the trusted proof boundary.

## Scope Boundary

A passing report proves all requirements represented by `ContractHolds` over
all exclusion-valid states of the declared universe. This is the complete
current verification scope.

The following are deliberately not implied:

- correctness of real-world facts or input assumptions;
- policy completeness or fitness for a business purpose;
- reachability, redundancy, or liveness properties;
- behavior outside the declared finite universe;
- properties not added to `ContractHolds` and the checker proof.

Adding a new claimed requirement means extending the contract, executable
checker, report, witnesses, and soundness proof together. This prevents a UI or
loader feature from silently becoming an unproved semantic claim.

Domain models and external-system adapters remain outside these layers. See
[DOMAIN_INTEGRATION.md](DOMAIN_INTEGRATION.md) for their dependency boundary and
release process.

## Source Layout

```text
MatCli.lean
MatCli/
|-- Types/
|-- Derivation/
|-- Verification/
|   |-- Contract.lean
|   |-- Diagnostics.lean
|   |-- Checker.lean
|   |-- Soundness.lean
|   `-- DiagnosticSoundness.lean
`-- Artifacts/
    |-- Schema.lean
    |-- Bundle.lean
    `-- Report.lean

MatCli/Artifacts.lean
VerifyMain.lean
Tests.lean
```

There is no remaining invariant soundness or finite-coverage gap. The package
uses Lean 4.15 with Std only and contains no unfinished proof placeholders or
custom logical assumptions.
