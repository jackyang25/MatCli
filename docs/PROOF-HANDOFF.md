# Proof handoff: invariant-level soundness bridge

This document specifies the remaining formal-verification work in MatCli. The
surrounding refactor (packaging, CLI, docs, decoupling) is complete; what remains
is pure Lean proof work in a small, well-isolated set of files.

## Context (for an agent with no prior knowledge of this repo)

MatCli is a Lean 4 (toolchain `leanprover/lean4:v4.15.0`, **Std only, no Mathlib**)
kernel that checks a ruleset against three safety invariants. There are two
parallel formulations of every concept:

- **Prop-level kernel** (trusted spec): pure, in `MatCli/Types`, `MatCli/Derivation`,
  `MatCli/Invariants`, `MatCli/Certificate`.
- **Bool-level runtime** (executable mirror): in `MatCli/Runtime`, used by the CLI
  `VerifyMain.lean`.

`MatCli/Runtime/Soundness.lean` already bridges the **derivation and acceptance**
layers (Bool ⇒ Prop), with no `sorry`. Study it first — reuse its lemmas and its
proof style.

Build / check:
```bash
lake build                                   # must stay green, zero sorry/axiom
lake env lean --run VerifyMain.lean -- --example
```

## The gap

The CLI (`VerifyMain.lean`) reports PASS/FAIL using three **Bool** checks in
`MatCli/Runtime/InvariantChecks.lean`:

```lean
def noContradictionB           (actions : List Action) (D : List (Verdict Action)) : Bool
def noIncompatibleObligationsB (alg : ActionAlgebraB Fact Action) (actions : List Action) (D : List (Verdict Action)) : Bool
def oughtImpliesCanB           (alg : ActionAlgebraB Fact Action) (actions : List Action) (F : FactSet Fact) (D : List (Verdict Action)) : Bool
```

These are **not yet proven** to imply the trusted Prop specifications in
`MatCli/Invariants/`:

```lean
-- MatCli/Invariants/NoContradiction.lean
def NoContradiction (R : List (Rule Fact Action)) : Prop :=
  ∀ (F : FactSet Fact) (a : Action),
    let D := Derive R F
    ¬ (D (.Obligated a) ∧ D (.Rejected a)) ∧ ¬ (D (.Allowed a) ∧ D (.Rejected a))

-- MatCli/Invariants/NoIncompatible.lean
def NoIncompatibleObligations (alg : ActionAlgebra Fact Action) (R : List (Rule Fact Action)) : Prop :=
  ∀ (F : FactSet Fact), let D := Derive R F
    ¬ ∃ (a b : Action), D (.Obligated a) ∧ D (.Obligated b) ∧ alg.Incompatible a b

-- MatCli/Invariants/OughtImpliesCan.lean
def OughtImpliesCan (alg : ActionAlgebra Fact Action) (R : List (Rule Fact Action)) : Prop :=
  ∀ (F : FactSet Fact) (a : Action), let D := Derive R F
    D (.Obligated a) → ¬ alg.Infeasible a F

-- MatCli/Invariants/InvariantSpec.lean
def AllInvariants (alg : ActionAlgebra Fact Action) (R : List (Rule Fact Action)) : Prop :=
  NoContradiction R ∧ NoIncompatibleObligations alg R ∧ OughtImpliesCan alg R
```

`MatCli/Runtime/` does not currently import `MatCli.Invariants` at all.

## Task 1 — invariant soundness bridge (primary)

Add lemmas (in `MatCli/Runtime/Soundness.lean` or a new
`MatCli/Runtime/InvariantSoundness.lean`) proving each Bool check implies its Prop
invariant, and combine into an `allInvariants_sound` connecting the CLI's
computation to `AllInvariants`.

Three real modeling obstacles you must resolve — do not hand-wave them:

1. **Bool `D` vs Prop `D`.** The Bool checks take `D : List (Verdict Action)`
   (from `derived rules F` in `MatCli.Runtime`), the Prop invariants use
   `Derive R F : Verdict Action → Prop`. `Soundness.lean` already has
   `derived_mem_sound` / `derived_mem_complete` relating list membership in
   `derived` to `Derive`. Reuse them.

2. **Bool `algB` vs Prop `alg`.** The Bool checks use `ActionAlgebraB` (Bool-valued);
   the Prop invariants use `ActionAlgebra` (Prop-valued). Introduce an agreement
   predicate and prove the bridge under it, e.g.
   ```lean
   structure AlgAgree (alg : ActionAlgebra Fact Action) (algB : ActionAlgebraB Fact Action) : Prop where
     incompat : ∀ a b, algB.Incompatible a b = true ↔ alg.Incompatible a b
     infeas   : ∀ a F, algB.Infeasible a F = true ↔ alg.Infeasible a F
   ```
   (Consider also proving that `buildActionAlgebra`/`buildActionAlgebraB` in the
   `Artifacts`/`Runtime` loaders produce an `AlgAgree` pair, so the guarantee
   reaches the loaded data — optional but valuable.)

3. **Finite check vs universal quantifier.** This is the crux. The Prop invariants
   quantify over **all** fact sets `∀ F` and **all** actions `∀ a`; the CLI checks
   only the finite `factSets` (rule premise sets) and the finite `actions` list.
   You must either (a) state the runtime guarantee as a per-`F`, per-`actions`
   bridge and prove the CLI's finite sweep implies the universal statement via a
   coverage argument (e.g. any `Verdict` that can be `Derive`d has its action in
   `actions`, and any `F` that changes the derived set is subsumed by a checked
   premise set), or (b) restrict the Prop invariants to the checked domain and
   document that restriction. Pick one and make the assumption explicit as a
   hypothesis; this is the "another math model" decision.

Suggested target signatures (adjust names/hypotheses as your model requires):

```lean
theorem noContradictionB_sound
    (actions : List Action) (R : List (Rule Fact Action)) (F : FactSet Fact)
    (hcover : ∀ v, Derive R F v → v.action ∈ actions) :
    noContradictionB actions (derived R F) = true →
      (∀ a, let D := Derive R F;
        ¬ (D (.Obligated a) ∧ D (.Rejected a)) ∧ ¬ (D (.Allowed a) ∧ D (.Rejected a)))

theorem noIncompatibleObligationsB_sound … 
theorem oughtImpliesCanB_sound …
```

## Task 2 — wire fact-exclusion into the invariants (secondary)

`MatCli/Types/FactConstraints.lean` defines `FactConstraints.valid fc F` but it is
never used by the invariants. The CLI already filters fact sets by
`validFactSetB`. Restrict the invariant quantifiers to valid fact sets, e.g.

```lean
def NoContradiction (fc : FactConstraints Fact) (R : List (Rule Fact Action)) : Prop :=
  ∀ (F : FactSet Fact), fc.valid F → ∀ (a : Action), …
```

and re-prove accordingly. Keep the unconstrained versions available if useful, or
generalize (an empty `FactConstraints` recovers the current statements). Update
`AllInvariants` and any references.

## Hard constraints

- **No `sorry`, no `admit`, no new `axiom`.** `grep -rn "sorry\|admit\|axiom" MatCli`
  must stay empty.
- **Keep the kernel pure.** Do not add `IO`, `Json`, or file access to
  `MatCli/Types`, `MatCli/Derivation`, `MatCli/Invariants`, `MatCli/Certificate`.
  New proofs about Bool checkers belong in `MatCli/Runtime`.
- **Std only** (no Mathlib). Match the existing hand-rolled Bool/List helper style
  in `Soundness.lean` (`bool_and_eq_true`, `any_eq_true_exists`, …).
- `lake build` must pass. Verify the CLI still runs:
  `lake env lean --run VerifyMain.lean -- --example` (expect three `PASS` lines).

## Definition of done

1. `allInvariants_sound` (or the three component lemmas) proven, connecting the
   Bool checks the CLI runs to `AllInvariants` under explicit, documented
   hypotheses.
2. Fact-exclusion `valid` wired into the invariant quantifiers.
3. Zero `sorry`/`axiom`; `lake build` green; `--example` still prints three `PASS`.
4. Update the "Known gap" section of `docs/ARCHITECTURE.md` to reflect what is now
   proven.
