/-
  MatCli.Invariants.NoContradiction

  For all fact sets `F` and actions `a`, letting `D = Derive(R, F)`:
    ¬(Obligated(a) ∈ D ∧ Rejected(a) ∈ D)
    ¬(Allowed(a) ∈ D ∧ Rejected(a) ∈ D)
-/
import MatCli.Derivation.Derive
import MatCli.Types.FactSet
import MatCli.Types.Rule
import MatCli.Types.Verdict

namespace MatCli.Invariants

open MatCli.Types
open MatCli.Derivation

universe u v
variable {Fact : Type u} {Action : Type v}

/--
No contradictory verdicts survive derivation.

This matches the spec's conflicting verdict pairs:
- `(Obligated(a), Rejected(a))`
- `(Allowed(a), Rejected(a))`
-/
def NoContradiction (R : List (Rule Fact Action)) : Prop :=
  ∀ (F : FactSet Fact) (a : Action),
    let D := Derive R F
    ¬ (D (.Obligated a) ∧ D (.Rejected a)) ∧
    ¬ (D (.Allowed a) ∧ D (.Rejected a))

end MatCli.Invariants
