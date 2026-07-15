/-
  MatCli.Types.FactConstraints

  Mutual exclusion constraints on facts: groups of facts where at most
  one can be true for any valid input state.

  These constraints define the admissible fact-state domain.
-/
import MatCli.Types.FactSet

namespace MatCli.Types

universe u

/--
Fact constraints are a list of exclusion groups. A fact set is valid iff each
group contributes at most one present fact.
-/
structure FactConstraints (Fact : Type u) where
  exclusionGroups : List (List Fact)

/-- A fact set respects a single exclusion group (at most one member present). -/
def FactConstraints.respectsGroup [DecidableEq Fact] (group : List Fact) (F : FactSet Fact) : Prop :=
  (group.eraseDups.filter (fun f => f ∈ F)).length ≤ 1

/-- A fact set is valid under the constraints (respects all exclusion groups). -/
def FactConstraints.valid [DecidableEq Fact] (fc : FactConstraints Fact) (F : FactSet Fact) : Prop :=
  ∀ group, group ∈ fc.exclusionGroups → FactConstraints.respectsGroup group F

end MatCli.Types
