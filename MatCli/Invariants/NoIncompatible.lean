/-
  MatCli.Invariants.NoIncompatible

  For all fact sets `F`, letting `D = Derive(R, F)`:
    ¬∃ a b, Obligated(a) ∈ D ∧ Obligated(b) ∈ D ∧ Incompatible(a, b)
-/
import MatCli.Derivation.Derive
import MatCli.Types.ActionAlgebra
import MatCli.Types.FactSet
import MatCli.Types.Rule
import MatCli.Types.Verdict

namespace MatCli.Invariants

open MatCli.Types
open MatCli.Derivation

universe u v
variable {Fact : Type u} {Action : Type v}

/--
No incompatible obligations: you cannot derive obligations for two actions
that are marked incompatible by the action algebra.
-/
def NoIncompatibleObligations (alg : ActionAlgebra Fact Action) (R : List (Rule Fact Action)) : Prop :=
  ∀ (F : FactSet Fact),
    let D := Derive R F
    ¬ ∃ (a b : Action),
        D (.Obligated a) ∧
        D (.Obligated b) ∧
        alg.Incompatible a b

end MatCli.Invariants
