/-
  MatCli.Invariants.InvariantSpec

  The Prop-level specification bundling all three kernel safety invariants:
    1. No contradictory verdicts
    2. No incompatible obligations
    3. Ought implies can

  This is the trusted specification. The executable checks that decide these
  properties live in `MatCli.Runtime.InvariantChecks`; connecting the two is
  the job of the soundness bridge in `MatCli.Runtime.Soundness`.
-/
import MatCli.Invariants.NoContradiction
import MatCli.Invariants.NoIncompatible
import MatCli.Invariants.OughtImpliesCan
import MatCli.Types.ActionAlgebra
import MatCli.Types.Rule

namespace MatCli.Invariants

open MatCli.Types

universe u v
variable {Fact : Type u} {Action : Type v}

/-- The conjunction of all kernel safety invariants for a ruleset `R`. -/
def AllInvariants (alg : ActionAlgebra Fact Action) (R : List (Rule Fact Action)) : Prop :=
  NoContradiction R ∧
  NoIncompatibleObligations alg R ∧
  OughtImpliesCan alg R

end MatCli.Invariants
