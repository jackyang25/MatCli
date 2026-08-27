# Overleaf Document Audit

Audit of `docs/OVERLEAF.md` (the drifted original) against the MatCli source
tree, and the record of what changed in `docs/OVERLEAF_REVISED.md`.

Every claim below was checked against the Lean source, and every example in the
revised document was executed against the built binary.

## 1. Identity drift

| Item | Was | Now |
|---|---|---|
| Title | *A Lean-Verified Clinical Hypergraph Universe: Types, Semantics, and System Invariants* | *MatCli: A Verified Checker for Finite Rule Systems* |
| Repository | `github.com/jackyang25/cohere` (dead) | `github.com/jackyang25/MatCli` |
| Framing | Clinical decision support kernel | Domain-agnostic finite rule-system checker |

The repository was refactored to a domain-agnostic kernel (commit `8dc4029`) and
renamed from Cohere (commit `e5a045a`). The document still described the
pre-refactor system. `grep -ri "clinical\|patient\|ontolog"` over the Lean
sources returns nothing; the kernel is parametric in `Fact` and `Action` and
imports no domain data.

## 2. Content in the document that does not exist in the code

Verified absent by grep across all `*.lean`, `*.json`, `*.sh`, `*.toml`:

| Document concept | Lines | Status |
|---|---|---|
| Authoring contract: three entry paths, held rules, conflict surfacing, option generation, coherence guarantee | ~200 | **Removed.** No trace in code. |
| Promotion policy / proof certificate / acceptance certificate | ~45 | **Removed.** Nothing gates a "runtime" on a proof artifact. |
| Advisory check (fast partial check during authoring) | ~15 | **Removed.** Not implemented. |
| Upstream ontology (synonym normalization, subclass closure, discretization) | ~15 | **Removed.** Replaced by the adapter obligations that are real. |
| Proof automation, incremental checking, tactic metaprograms | ~15 | **Removed.** `verify` re-checks the whole bundle. |
| Fact-to-rule index, "effectively constant per case" | ~5 | **Removed.** No index exists; see §4. |
| Action acceptance (`Accept` iff Obligated, or Allowed with no rejection) | ~8 | **Reframed.** Not in the kernel; acceptance policy is the consumer's. |
| Six clinical examples A–F | ~180 | **Replaced** by three examples drawn from `data/example` and executed. |

That is roughly 480 lines of the 955-line original describing machinery that
does not exist.

## 3. Real content the document omitted entirely

Each of these is a load-bearing part of the shipped package:

- **`Bundle` as the sole semantic input.** Six declared tables; executable and
  `Prop` definitions consume the same value.
- **`WellFormed` — the fourth check.** The document said "three invariants"
  throughout; `Report` has four check fields and `Report.passed` is their
  conjunction.
- **`verify_iff_contract` as a biconditional.** The document claimed only that
  "Lean proves three invariant theorems." The reverse direction (no false
  failures) was never stated, and it is what stops a checker from being
  trivially sound by rejecting everything.
- **Proved coverage.** `SameFacts` set-equivalence, `canonicalFacts`,
  `admissible_has_checked_representative`, and the preservation lemmas.
  Coverage is established, not assumed.
- **The whole findings layer.** `Finding`, `DescribesViolation`,
  `finding_sound`, `failed_has_finding`, `passed_iff_findings_empty`, the
  100-finding cap and `truncated` flag.
- **The whole artifact layer.** Four JSON files, schema `1.0`, `LoadError`
  taxonomy, retained provenance, `VerificationResult.report_eq`,
  `reportToJson`.
- **CLI exit codes** 0 / 1 / 2 / 3.
- **A full scope boundary.** The original had one sentence; reachability,
  liveness, completeness, and redundancy were never disclaimed.

## 4. Claims that were wrong, not just missing

| Claim in original | Reality |
|---|---|
| "`Disallowed(a)`: … This is the default — actions are disallowed unless explicitly allowed or obligated." | `Disallowed` appears in no conflicting pair and in no safety check. It is **inert**. There is no default mechanism, and absence of a verdict is not `Disallowed`. Verified: a bundle deriving `Obligated(A)` and `Disallowed(A)` in one state **passes**. |
| "Premise matching is `O(|R| · |P|)` … runtime cost is effectively constant per case." | Verification is `O(2^n · |R|² · |P|)`. The `2^n` is subset enumeration; the `|R|²` is `shadowedB`, which scans every rule for each rule. No index exists. |
| `Rule ≡ Pf(Fact) × Verdict(Action)` | `Rule` also carries `id : String` and `source : Option String`. These are semantic, not adapter decoration — findings quote them. |
| "`Incompatible`/`Infeasible`/`MutuallyExclusive` … signatures are declared in the Lean library; content comes from artifacts." | They are not abstract predicate parameters. They are definitions over concrete `Bundle` list fields. |
| "A fact set `F` is *valid* iff for every exclusion group `G`, `|F ∩ G| ≤ 1`." | `Admissible` has **two** conjuncts: `facts ⊆ declaredFacts` **and** exclusion validity. The document only ever stated the second. |
| "Lean proves … over all possible fact combinations" | Over all *admissible* states of the *declared* universe. Undeclared facts are outside the quantified domain. |

Two semantic properties were also undocumented and are now stated, both
verified by execution:

- **Agreement does not shadow.** Shadowing requires a *conflicting* verdict, so
  `Rejected` never shadows `Rejected`. This is why `EX-0003` survives in the
  sample bundle.
- **Shadowing is one pass, not a fixpoint.** A shadowed rule can still shadow
  another, because the definition asks only that the stronger rule *fires*.

## 5. Terminology unified

The original used several words for one thing and one word for several things.
The revised document fixes a single sense per term (§2, Terminology) and never
uses the retired wording.

| Retired | Canonical | Why it mattered |
|---|---|---|
| "invariant" | safety requirement | "Invariant" appears nowhere in the code, and implied a fourth-check-free model. |
| "authoring contract" | *(removed)* | Collided head-on with `ContractHolds`. "Contract" now has exactly one meaning. |
| "mutual exclusion group", `MutuallyExclusive` | exclusion group | Code name is `FactConstraints.exclusionGroups`. |
| "valid fact set" | admissible | Forced both conjuncts of `Admissible` into view. |
| "ruleset" for the whole input | bundle | Rules are one of six fields; the contract is a property of a bundle. |
| "ontology" | *(removed)* / adapter | No such component; the real obligations belong to the consumer's adapter. |
| "proof certificate" | report | Nothing in the code emits or checks a certificate. |
| "build fails" | verification fails / exit code 1 | There is no build gate; there is a checker with exit codes. |
| "clinical hypergraph universe" | declared universe | "Hyperedge" survives once, as the graph-theoretic synonym for a rule that the code comment uses. |

## 6. Structure

The original's four "layers" (types, derivation, invariants, authoring
contract) did not match the code, and one of the four did not exist. The
revised document uses ten orthogonal sections in dependency order — what can be
named, what is declared, what follows, what must hold, how it is established,
what a failure returns, how it is packaged, what a consumer may do, and what is
not claimed.

The original's appendix restated the body's definitions verbatim. That is the
exact mechanism by which the document drifted from the code in the first place,
so it was cut; the body is now the single source of truth. Only the stable-code
tables remain in the appendix, because they appear nowhere else.

Net effect: 955 → 771 lines, with roughly 480 lines of non-existent machinery
removed and the entire checker, findings, artifact, and boundary story added.

## 7. Repository changes

- `docs/ARCHITECTURE.md`: "three behavioral requirements" → "three safety
  requirements"; dropped the last remaining use of "invariant".

No source changes. The code was the ground truth for this audit, not the
subject of it.

## 8. How the examples were verified

```sh
lake build
lake env lean --run VerifyMain.lean -- --example          # 12 admissible states, exit 0
```

The conflict example, its finding output, its JSON form, and the
specificity-resolution fix were each run as standalone bundles. The
`Disallowed`-inertness and shadow-chain properties were confirmed with a probe
calling `firesB`, `shadowedB`, and `derivedVerdicts` directly.
