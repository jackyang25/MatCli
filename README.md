# MatCli

Formally verified kernel for rule-based decision systems, written in Lean 4.

[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-4_(v4.15.0)-blue.svg)](https://lean-lang.org/)
[![Lake](https://img.shields.io/badge/build-Lake-lightgrey.svg)](https://github.com/leanprover/lake)

---

MatCli takes a **ruleset** — a set of `{facts} → {verdict}` rules — together with a
few **axiom tables**, and checks that it satisfies three safety invariants. The
kernel is a pure Lean specification, **parametric in the `Fact` and `Action`
types**: no domain (clinical, financial, or otherwise) is baked in. Any domain is
supplied as data.

## The three phases

| Phase | What happens | Where |
|-------|--------------|-------|
| **1. Compile** | Build the trusted kernel, the JSON loaders, and the Bool-backed runtime checker. | `lake build` |
| **2. Author** | Humans write rules and axiom tables as JSON artifacts. The authoring layer specifies conflict detection, rule-admission paths, and option generation. | `data/…`, `import MatCli.Authoring` |
| **3. Verify** | Run the three invariants over the ruleset; nonzero exit on failure (CI-gateable). | `matcli-verify` |

## Safety invariants

| # | Invariant | Statement |
|---|-----------|-----------|
| 1 | No contradiction | `Obligated(a)` and `Rejected(a)` never co-derive; nor do `Allowed(a)` and `Rejected(a)` |
| 2 | No incompatible obligations | Two actions marked incompatible are never both `Obligated` |
| 3 | Ought implies can | `Obligated(a)` never triggers an infeasibility entry |

Verdicts are `Obligated`, `Allowed`, `Disallowed`, `Rejected`. When multiple rules
co-fire, a **more specific rule** (a strict superset of premises, same action)
shadows the more general one — so conflicts can be resolved by specificity.

## Repository layout

```
MatCli.lean            Library root — `import MatCli` = trusted kernel only (pure, no IO)
MatCli/
├── Types/             FactSet, Rule, Verdict, ActionAlgebra, FactConstraints
├── Derivation/        Firing, Specificity/Shadowing, Derive
├── Invariants/        NoContradiction, NoIncompatible, OughtImpliesCan, InvariantSpec
├── Certificate/       Accept/Reject predicate
├── Authoring.lean     `import MatCli.Authoring` — conflict detection, admission paths, options
├── Artifacts/         `import MatCli.Artifacts` — JSON schema + loaders (IO)
├── Runtime/           `import MatCli.Runtime` — Bool-backed checker + soundness bridges (IO)
└── Examples/          Worked examples (not built by default)

data/
├── example/           Domain-neutral sample ruleset + axiom tables
└── obstetrics/        A clinical illustration (one example among many)

VerifyMain.lean        CLI entry point (matcli-verify)
scripts/verify.sh      Build + verify wrapper
docs/ARCHITECTURE.md   Design, trust boundary, and JSON artifact schema
```

## Build

```bash
lake build
```

## Verify

Run the bundled domain-neutral sample:

```bash
scripts/verify.sh
# equivalently:
lake env lean --run VerifyMain.lean -- --example
```

Run your own ruleset:

```bash
scripts/verify.sh --rules R.json --incompat I.json --infeasible F.json [--exclusions E.json]
```

`--rules`, `--incompat`, and `--infeasible` are required (or use `--example`);
`--exclusions` is optional. Any argument set forwards to `matcli-verify`.

Before the invariant sweep, the artifacts are checked for **well-formedness**
(every referenced action/fact is declared; verdict kinds are legal). Malformed
input is reported up front rather than silently mis-verified — see
`data/malformed/` for a worked failure.

Exit codes: `0` all invariants hold · `1` an invariant failed · `2` bad
arguments · `3` artifacts not well-formed.

> **Note on the native binary.** `lake exe matcli-verify …` also works, but on some
> macOS setups the native binary hits a dyld `SG_READ_ONLY` segment error. The
> interpreter form above (`lake env lean --run …`) works everywhere; that is what
> `scripts/verify.sh` uses.

## Bring your own ruleset

Four JSON artifacts drive verification. See [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md)
for the full schema; the short version:

- **Ruleset** (`--rules`): `{ version, domain, facts[], actions[], rules[] }`, where each
  rule is `{ id, premises[], out: { kind, action } }` and `kind ∈ {Obligated, Allowed, Disallowed, Rejected}`.
- **Incompatibility table** (`--incompat`): `{ pairs: [{ a, b }] }` — action pairs that may never both be `Obligated`.
- **Infeasibility table** (`--infeasible`): `{ entries: [{ action, premises[] }] }` — an action is infeasible when some entry's premises are a subset of the fact set. Empty means everything is feasible.
- **Fact-exclusions table** (`--exclusions`, optional): `{ groups: [{ facts[] }] }` — at most one fact per group may hold in a valid fact set.

Facts and actions are arbitrary strings; MatCli imposes no ontology.

## Using as a library

```lean
import MatCli              -- trusted kernel only (pure, no IO)
import MatCli.Authoring    -- + conflict detection, admission paths, option generation
import MatCli.Artifacts    -- + JSON schema types and loaders
import MatCli.Runtime      -- + Bool-backed checker and soundness bridges
```

As a Lake dependency:

```toml
[[require]]
name = "matcli"
git = "https://github.com/jackyang25/matcli.git"
```

## Trust boundary

The kernel (`Types`, `Derivation`, `Invariants`, `Certificate`) is pure, parametric,
and free of `sorry`/`axiom`. The `Runtime` layer provides Bool-backed, executable
checkers; `Runtime/Soundness.lean` bridges the derivation/acceptance layer to the
kernel specifications. Connecting the three **invariant** checks to their Prop-level
specifications (`noContradictionB_sound`, etc.) is in progress — see
[`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md).

## License

MIT — see [LICENSE](LICENSE).
