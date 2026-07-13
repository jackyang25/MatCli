# MatCli Architecture

MatCli is a formally verified kernel for rule-based decision systems. This
document describes the three-phase model, the layering and trust boundary, the
JSON artifact schema, and the known verification gap.

## Design goals

- **Domain-agnostic.** The kernel is parametric in `Fact` and `Action`. No
  ontology is baked in; every domain arrives as data.
- **Reusable / decoupled.** A consumer can depend on the trusted kernel alone,
  supply their own ruleset and axiom tables, and run verification with no code
  changes.
- **Sound by construction.** The kernel is a pure Lean specification with no
  `sorry` and no custom axioms.

## The three phases

```
        ┌──────────────┐     ┌──────────────┐     ┌──────────────┐
        │ 1. COMPILE   │ ──▶ │ 2. AUTHOR    │ ──▶ │ 3. VERIFY    │
        │ kernel +     │     │ rules +      │     │ 3 invariants │
        │ loader +     │     │ axiom tables │     │ over ruleset │
        │ runtime      │     │ (JSON)       │     │ (CI-gateable)│
        └──────────────┘     └──────────────┘     └──────────────┘
```

1. **Compile** — `lake build` builds the trusted kernel (pure spec), the JSON
   loaders (`MatCli.Artifacts`), and the Bool-backed runtime checker
   (`MatCli.Runtime`).
2. **Author** — humans write a ruleset and three axiom tables as JSON artifacts.
   The authoring layer (`MatCli.Authoring`) specifies, at the proof level, the
   three authoring capabilities: conflict detection, rule-admission paths, and
   option generation.
3. **Verify** — `matcli-verify` first runs a **well-formedness** pass over the
   artifacts (`MatCli.Artifacts.Validate`: every referenced action/fact is
   declared, verdict kinds are legal), then derives verdicts for each fact set
   and checks the three safety invariants, exiting nonzero on any failure.
   Well-formedness lints are structural checks on the input, distinct from the
   safety invariants.

## Layering and imports

Imports flow one way; the kernel never depends on IO.

```
MatCli            (kernel)      pure Prop/data — Types, Derivation, Invariants, Certificate
  ▲
MatCli.Authoring  (optional)    pure analysis predicates over rulesets
MatCli.Artifacts  (optional)    JSON schema + loaders            ── IO
MatCli.Runtime    (optional)    Bool checkers + soundness bridge ── IO, depends on Artifacts
```

- `import MatCli` yields the **trusted kernel only**. It pulls in no authoring,
  artifacts, or runtime code, and no IO.
- `MatCli.Runtime` depends on `MatCli.Artifacts` (never the reverse), so the
  loader layer stays independent of the executable checker.
- Worked examples under `MatCli.Examples.*` are excluded from the default build
  (see `lakefile.toml`). Check one directly with
  `lake env lean MatCli/Examples/ObstetricsDemo.lean`.

## Trust boundary

The kernel is the trusted computing base:

- `MatCli.Types`, `MatCli.Derivation`, `MatCli.Invariants`, `MatCli.Certificate`
  are pure, parametric, and free of `sorry`/`axiom`.
- `MatCli.Invariants.InvariantSpec.AllInvariants` bundles the three invariants as
  the Prop-level specification.

The runtime is an **executable mirror**:

- `MatCli.Runtime.InvariantChecks` defines `noContradictionB`,
  `noIncompatibleObligationsB`, `oughtImpliesCanB` — the Bool checks the CLI runs.
- `MatCli.Runtime.Soundness` proves the derivation/acceptance layer of the mirror
  sound and complete against the kernel.

### Known gap (in progress)

The **invariant-level** soundness bridge is not yet complete: the Bool checks in
`InvariantChecks` are not yet proven to imply the Prop invariants in
`Invariants/*`. The missing lemmas are, schematically:

```
theorem noContradictionB_sound            : noContradictionB … = true → NoContradiction …
theorem noIncompatibleObligationsB_sound  : noIncompatibleObligationsB … = true → NoIncompatibleObligations …
theorem oughtImpliesCanB_sound            : oughtImpliesCanB … = true → OughtImpliesCan …
```

Relatedly, `FactConstraints.valid` is defined but not yet used to restrict the
`∀ (F : FactSet)` quantifier in the invariant statements to *valid* fact sets.
Until these land, the CLI's PASS/FAIL is an unverified computation with respect
to the trusted specification.

## JSON artifact schema

All artifacts are stringly-typed; facts and actions are arbitrary strings. Field
definitions live in `MatCli/Artifacts/Schema.lean`. Unknown fields are ignored.

### Ruleset (`--rules`)

```json
{
  "version": "1.0",
  "domain": "example",
  "facts":   ["Amount.High", "Request.Flagged"],
  "actions": ["Approve", "Escalate"],
  "rules": [
    {
      "id": "EX-0002",
      "premises": ["Amount.High"],
      "out": { "kind": "Obligated", "action": "Approve" },
      "source": "optional provenance note"
    }
  ]
}
```

`kind` ∈ `{ "Obligated", "Allowed", "Disallowed", "Rejected" }`. A rule *fires*
when its `premises` are a subset of the fact set. When two rules co-fire on the
same action, the one with the strictly larger premise set shadows the other.

### Incompatibility table (`--incompat`)

```json
{ "version": "1.0", "pairs": [ { "a": "Approve", "b": "Deny" } ] }
```

Action pairs that may never both be `Obligated` (invariant 2).

### Infeasibility table (`--infeasible`)

```json
{ "version": "1.0", "entries": [ { "action": "Approve", "premises": ["Locked"] } ] }
```

An action is infeasible under a fact set when some entry's `premises` are a subset
of it. Empty `entries` means every action is feasible (invariant 3).

### Fact-exclusions table (`--exclusions`, optional)

```json
{ "groups": [ { "facts": ["Amount.Low", "Amount.High"] } ] }
```

At most one fact per group may hold in a *valid* fact set; fact sets violating a
group are excluded from verification.

## Sample data

- `data/example/` — a domain-neutral request-approval sample. It exercises
  specificity shadowing (rule `EX-0005` overrides `EX-0002`) and passes all three
  invariants. Run with `--example`.
- `data/obstetrics/` — a clinical illustration, one example among many. Run with
  explicit `--rules … --incompat … --infeasible … --exclusions …` paths.
