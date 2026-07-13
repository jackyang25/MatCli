/-
  MatCli.Authoring.AdmissionPaths

  Rule-admission paths for a proposed new rule (these describe how a
  candidate rule may enter an existing ruleset -- not filesystem paths):
    1. Clean entry — no conflicts, rule enters directly.
    2. Specificity resolution — conflict exists but is resolved by specificity.
    3. Guided resolution — conflicting independent premises; conflict is surfaced.

  This module defines the *logical* predicates corresponding to these paths.
-/
import MatCli.Authoring.ConflictDetection
import MatCli.Derivation.Specificity
import MatCli.Types.Rule

namespace MatCli.Authoring

open MatCli.Types
open MatCli.Derivation

universe u v
variable {Fact : Type u} {Action : Type v}

/-- Path 1: the new rule has no conflicting counterpart in the existing ruleset. -/
def CleanEntry (R : List (Rule Fact Action)) (rNew : Rule Fact Action) : Prop :=
  ∀ rOld, rOld ∈ R -> ¬ ConflictingRules rNew rOld

/--
Path 2 (minimal form): there exists a conflicting rule, but premises are not independent,
so specificity ordering can resolve the overlap (one premise set is a subset of the other).
-/
def SpecificityResolvable (R : List (Rule Fact Action)) (rNew : Rule Fact Action) : Prop :=
  ∃ rOld, rOld ∈ R ∧
    ConflictingRules rNew rOld ∧
    ¬ IndependentPremises rNew rOld

/-- Path 3: there exists a guided conflict with some existing rule. -/
def GuidedResolutionNeeded (R : List (Rule Fact Action)) (rNew : Rule Fact Action) : Prop :=
  ∃ rOld, rOld ∈ R ∧ GuidedConflict rNew rOld

end MatCli.Authoring
