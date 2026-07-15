# MatCli

MatCli is a Lean 4 package for mechanically verifying finite rule systems.

A verification bundle contains its declared facts and actions, rules, fact
exclusions, action incompatibilities, and infeasibility conditions. MatCli
checks structural integrity and three safety requirements across every valid
combination of declared facts.

## Verified Contract

For a bundle `bundle`, the public checker and theorem are:

```lean
MatCli.Verification.verify bundle

MatCli.Verification.Soundness.verify_iff_contract :
  (MatCli.Verification.verify bundle).passed = true ↔
    MatCli.Verification.ContractHolds bundle
```

`ContractHolds bundle` means:

- Every rule and axiom entry references declared facts and actions.
- The quantified state domain is every declared-fact combination respecting exclusions.
- No valid state derives contradictory verdicts.
- No valid state obligates incompatible actions.
- No valid state obligates an infeasible action.

The checker enumerates the full finite fact space internally. Its correctness
theorem has no external coverage or Bool/Prop agreement assumptions, and proves
both soundness and completeness.

This is a scoped guarantee: MatCli proves every requirement represented by
`ContractHolds`; it does not claim correctness for requirements that were not
formalized.

## Interaction Model

The package has one semantic input, one executable result, and one proof-level
output:

```text
Verification.Bundle
        │
        ▼
Verification.verify
        │
        ▼
Verification.Report ── passed = true ──▶ ContractHolds
```

The JSON adapter follows the same path:

```text
Artifacts.Paths ── loadBundle ──▶ LoadedBundle.bundle ── verify ──▶ Report
```

The Prop definitions and executable checker consume the same bundle value.
There are no parallel runtime algebra or constraint models to synchronize.

## Safety Requirements

| Requirement | Meaning |
|---|---|
| `noContradiction` | `Obligated(a)` and `Rejected(a)` never co-derive; neither do `Allowed(a)` and `Rejected(a)` |
| `noIncompatibleObligations` | Actions declared incompatible are never both obligated |
| `oughtImpliesCan` | An obligated action never matches an infeasibility condition |

When rules with conflicting verdicts target the same action, a firing rule with
a strict superset of premises shadows the more general rule.

## Build And Run

```bash
lake build
lake env lean --run VerifyMain.lean -- --example
```

Expected example output:

```text
PASS well_formed
PASS no_contradictory_verdicts
PASS no_incompatible_obligations
PASS ought_implies_can
OK: checked 12 admissible states (ruleset example v1.0).
```

Verify another bundle:

```bash
lake env lean --run VerifyMain.lean -- \
  --rules rules.json \
  --incompat incompatible.json \
  --infeasible infeasible.json \
  --exclusions fact-exclusions.json
```

`scripts/verify.sh` builds the project and forwards arguments to the same CLI.

On macOS installations where Lean's generated native binary triggers a dyld
`SG_READ_ONLY` segment error, use the interpreter command above or
`scripts/verify.sh`. The verifier and proof build are unaffected.

Exit codes are `0` for a verified contract, `1` for a safety failure, `2` for
invalid arguments, and `3` for malformed or structurally invalid artifacts.

## Package Structure

```text
MatCli.lean                       Pure package entry point
MatCli/
├── Types/                        FactSet, Verdict, Rule, FactConstraints
├── Derivation/                   Firing, specificity, shadowing, derivation
├── Verification/
│   ├── Contract.lean             Bundle, admissibility, safety contract
│   ├── Checker.lean              Exhaustive checker and Report
│   └── Soundness.lean            Correctness proof and final equivalence
└── Artifacts/
    ├── Schema.lean               External JSON records
    └── Bundle.lean               Single JSON-to-Bundle adapter

MatCli/Artifacts.lean             IO adapter entry point
VerifyMain.lean                   Thin CLI
```

Library use requires one import:

```lean
import MatCli
```

JSON loading is the only optional boundary:

```lean
import MatCli.Artifacts
```

## Finite-State Cost

Verification is exhaustive and therefore checks up to `2^n` states for `n`
declared facts, before exclusions remove invalid states. This is intentional:
the current package favors a small, auditable verified algorithm. Large domains
will require a separately verified symbolic or reduced-state strategy.

## Trust Boundary

The contract, checker, enumeration coverage, derivation reflection, and final
correctness theorem are pure Lean using Std only. The source contains no `sorry`,
`admit`, or custom axioms. JSON parsing and terminal output stay in the artifact
and CLI boundary.

See [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) for the proof and layer model.

## License

MIT, see [LICENSE](LICENSE).
