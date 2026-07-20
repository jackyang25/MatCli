# Fitting MatCli to a Domain

MatCli verifies a closed, finite rule model. A domain package supplies the
meaning of that model and connects it to an external system.

## Dependency Boundary

```text
Bundle release:
  Domain sources -> Domain package -> MatCli.Artifacts (optional) -> verify

Runtime use:
  External record -> System adapter -> Declared fact state -> derive verdicts

Both paths depend on the MatCli kernel. The kernel does not depend on them.
```

Dependencies point toward the kernel. The kernel must not import domain data,
ontologies, application schemas, or external-system clients.

## Responsibilities

| Part | Responsibility |
|---|---|
| MatCli kernel | Derive verdicts and verify the finite rule contract |
| Artifact adapter | Load versioned JSON and render typed results |
| Domain package | Define facts, actions, rules, constraints, and sources |
| System adapter | Convert external records into declared domain facts |
| Domain owner | Approve the scope, sources, mappings, and rule meaning |

The domain package can use the JSON artifact format or construct a typed
`Verification.Bundle` directly. The JSON adapter is optional.

## Integration Process

### 1. Set the scope

Choose one bounded decision problem. State what a passing report is intended to
guarantee and what remains outside the model.

### 2. Define the domain vocabulary

List the finite facts and actions. Represent values or ranges as explicit fact
tokens. Add exclusion groups for facts that cannot be true together.

Keep the fact universe small. Verification examines up to `2^n` states for `n`
declared facts before exclusions remove invalid states.

### 3. Encode the policy

Add rules with stable IDs and source references. Define:

- action pairs that cannot both be obligated;
- conditions that make an action infeasible;
- more-specific rules that intentionally override conflicting general rules.

### 4. Validate the model

Create positive, negative, boundary, and exception cases. Domain experts must
confirm the vocabulary, sources, rules, and expected results.

MatCli detects violations of its formal contract. It does not establish that a
source is authoritative, a rule is correct, or the policy is complete.

### 5. Verify before release

Run verification whenever the domain bundle changes. Treat a failed report as
a release failure.

```bash
lake env lean --run VerifyMain.lean -- \
  --rules rules.json \
  --incompat incompatible.json \
  --infeasible infeasible.json \
  --exclusions fact-exclusions.json \
  --json
```

Store the bundle version, verification report, and reviewed source set
together. Deploy the exact bundle that produced the passing report.

### 6. Connect the runtime system

After bundle verification, runtime code can call `derivedVerdicts` for a fact
state. The system adapter must first confirm that the state uses declared facts
and satisfies all fact constraints.

The adapter must reject unknown, invalid, or ambiguous input instead of
guessing a mapping.

The consumer remains responsible for authorization, persistence, user
interaction, monitoring, and the meaning of each resulting action.

Revalidate the adapter and rerun MatCli when a source, rule, mapping, fact,
action, or constraint changes.

## Suggested Domain Layout

Keep domain implementations outside the kernel:

```text
domain-name/
|-- rules.json
|-- incompatible.json
|-- infeasible.json
|-- fact-exclusions.json
|-- sources/
|-- validation/
`-- adapter/
```

The generic fixtures under `data/` test MatCli itself. They are not templates
for domain authority or evidence.
