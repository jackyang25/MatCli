/-
  MatCli.Derivation.Derive

  The core derivation function:
    Derive(R, F) = { v(a) | (P → v(a)) ∈ Fired(R,F) \ Shadowed(R,F) }
-/

import MatCli.Derivation.Firing
import MatCli.Derivation.Specificity
import MatCli.Types.FactSet
import MatCli.Types.Rule
import MatCli.Types.Verdict

namespace MatCli.Derivation

open MatCli.Types

universe u v
variable {Fact : Type u} {Action : Type v}

/--
Derived verdicts as a logical set (`Verdict Action -> Prop`).

A verdict is derived iff it is the output of some fired rule that is not shadowed.
-/
def Derive (R : List (Rule Fact Action)) (F : FactSet Fact) : Verdict Action -> Prop :=
  fun v =>
    ∃ r, r ∈ R ∧
      Fires r F ∧
      ¬ Shadowed R F r ∧
      r.out = v

end MatCli.Derivation
