/-
  MatCli.Types.Rule

  A rule (hyperedge) pairs a finite collection of fact premises
  with a verdict on an action:
    Rule ≡ Pf(Fact) × Verdict(Action)
-/
import MatCli.Types.FactSet
import MatCli.Types.Verdict

namespace MatCli.Types

/-
  Parametric kernel: `Rule` is generic over `Fact` and `Action` types.
-/
universe u v

/-- A traceable hyperedge rule with finite premises and one verdict. -/
structure Rule (Fact : Type u) (Action : Type v) where
  /-- Stable consumer-facing identifier. -/
  id : String := ""
  /-- Optional source citation or policy reference. -/
  source : Option String := none
  premises : FactSet Fact
  out : Verdict Action
deriving DecidableEq, Repr

end MatCli.Types
