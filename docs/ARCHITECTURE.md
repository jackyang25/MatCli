# MatCli Architecture

MatCli verifies one closed, finite rule-system contract. The architecture is
organized around a single semantic value rather than parallel specification and
runtime models.

## Public Contract

`MatCli.Verification.Bundle Fact Action` contains:

- `declaredFacts`
- `declaredActions`
- `rules`
- `constraints` containing fact-exclusion groups
- `incompatibilities`
- `infeasibilities`

The complete Prop-level conclusion is
`MatCli.Verification.ContractHolds bundle`. It contains two obligations:

1. `WellFormed bundle`: every rule and axiom reference is declared.
2. Every `bundle.Admissible facts` state satisfies `StateSafety bundle facts`.

A state is admissible when it is a subset of `declaredFacts` and satisfies all
fact exclusions. `StateSafety` groups the three named safety requirements:
no contradictory verdicts, no incompatible obligations, and ought-implies-can.

## One Verification Flow

```text
                         pure, generic, mechanically checked
┌──────────────────────────────────────────────────────────────────────┐
│ Verification.Bundle                                                 │
│        │                                                             │
│        ├──▶ Derivation semantics: Fires / Shadowed / Derive          │
│        │                                                             │
│        └──▶ Verification.verify ──▶ Verification.Report              │
│                                      │                               │
│                                      │ passed = true                 │
│                                      ▼                               │
│                                ContractHolds                         │
│                    (`Soundness.verify_iff_contract`)                 │
└──────────────────────────────────────────────────────────────────────┘

                         external IO adapter
┌──────────────────────────────────────────────────────────────────────┐
│ Artifacts.Paths ──▶ Artifacts.loadBundle ──▶ Verification.Bundle     │
└──────────────────────────────────────────────────────────────────────┘
```

`import MatCli` exposes the pure package. `import MatCli.Artifacts` adds the
single JSON/IO adapter. The CLI performs no semantic checking of its own.

## Exhaustive Coverage

`Verification.Checker.allSubsets` enumerates every subset of the declared fact
list. `admissibleStates` filters this list using the executable exclusion check.

The correctness proof does not assume that enumeration is complete. It proves:

- Filtering a declared fact list by any membership predicate produces an
  element of `allSubsets`.
- Every admissible list-represented state has a set-equivalent enumerated
  representative.
- Fact exclusions, rule firing, shadowing, derivation, and infeasibility are
  preserved by set equivalence.
- The Bool exclusion predicate agrees with `FactConstraints.valid`.

Consequently, the finite `List.all` sweep covers every admissible state in the
Prop contract, including states whose order or duplicate representation differs
from the canonical enumerated state.

## Correctness Proof

`Verification.Soundness` establishes the result in four stages:

1. Bool/list primitives reflect membership and subset propositions.
2. Executable firing, shadowing, and derived-verdict membership agree with
   `Derive`.
3. Structural and state checks correspond to their Prop definitions.
4. Internal enumeration coverage lifts every checked state result to
   `ContractHolds`.

The final correctness theorem is:

```lean
theorem verify_iff_contract (bundle : Bundle Fact Action) :
  (verify bundle).passed = true ↔ ContractHolds bundle
```

It has no caller-supplied well-formedness, action-coverage, algebra-agreement,
or fact-set-coverage hypotheses. The forward direction prevents false passes;
the reverse direction proves that a bundle satisfying the contract passes.

## Semantic Roles

The data categories have distinct roles:

- Fact exclusions define the admissible state domain; they are not a fourth
  safety requirement.
- Incompatibility and infeasibility entries are axioms against which two safety
  requirements are evaluated.
- Rules and derivation define system behavior.
- `WellFormed` establishes referential integrity before that behavior can be
  certified.
- `StateSafety` defines the behavioral guarantee.

This separation keeps assumptions, semantics, and verified conclusions
explicit without creating alternate entry points.

## Artifact Boundary

External artifacts remain split by data concern but enter the package
through one value and one function:

```lean
structure Artifacts.Paths
def Artifacts.loadBundle (paths : Paths) : IO LoadedBundle
```

The ruleset declares the finite fact/action universe. The other files contain
incompatibility pairs, infeasibility conditions, and optional fact exclusions.
Unknown verdict kinds fail during conversion; undeclared references make the
verified report's `wellFormed` field false.

## Cost And Scope

The verified algorithm is exhaustive, with worst-case `2^n` states for `n`
declared facts. Exclusions reduce the checked set but do not change the
worst-case bound.

`ContractHolds` is comprehensive for its stated structural and safety
requirements. Domain truth, policy completeness, unreachable-rule analysis,
and other unstated requirements are outside this contract and require new,
explicit properties before they can be claimed.

## Trust Boundary

Types, derivation, the contract, checker, and soundness proof are pure Lean 4
with Std only. JSON parsing and CLI output are outside the semantic kernel. No
kernel module imports IO, JSON, or filesystem APIs.
