/-
  MatCli.Verification.Contract

  The complete, pure contract for a finite rule system. A bundle owns its
  declared universe, rules, and constraint tables. `ContractHolds` is the single
  proposition established by the verified checker.
-/
import MatCli.Derivation.Derive
import MatCli.Types.FactConstraints

namespace MatCli.Verification

open MatCli.Types
open MatCli.Derivation

universe u v
variable {Fact : Type u} {Action : Type v}

/-- An unordered pair of actions that may not be obligated together. -/
structure IncompatiblePair (Action : Type v) where
  left : Action
  right : Action
deriving Repr

/-- An action is infeasible whenever `whenFacts` are present. -/
structure InfeasibleWhen (Fact : Type u) (Action : Type v) where
  action : Action
  whenFacts : FactSet Fact
deriving Repr

/--
All data needed to verify one finite rule system. This is the sole semantic
input to verification; executable and Prop-level definitions consume the same
value, avoiding parallel models that can drift.
-/
structure Bundle (Fact : Type u) (Action : Type v) where
  declaredFacts : List Fact
  declaredActions : List Action
  rules : List (Rule Fact Action)
  constraints : FactConstraints Fact
  incompatibilities : List (IncompatiblePair Action)
  infeasibilities : List (InfeasibleWhen Fact Action)

namespace Bundle

/-- The fact state is within the declared universe and respects exclusions. -/
def Admissible [DecidableEq Fact]
    (bundle : Bundle Fact Action) (facts : FactSet Fact) : Prop :=
  List.Subset facts bundle.declaredFacts ∧ bundle.constraints.valid facts

/-- The bundle declares this unordered action pair as incompatible. -/
def Incompatible (bundle : Bundle Fact Action) (left right : Action) : Prop :=
  ∃ pair, pair ∈ bundle.incompatibilities ∧
    ((pair.left = left ∧ pair.right = right) ∨
     (pair.left = right ∧ pair.right = left))

/-- Some infeasibility entry for the action applies in the given fact state. -/
def Infeasible (bundle : Bundle Fact Action)
    (action : Action) (facts : FactSet Fact) : Prop :=
  ∃ entry, entry ∈ bundle.infeasibilities ∧ entry.action = action ∧
    List.Subset entry.whenFacts facts

end Bundle

/-- Referential integrity for every rule and constraint-table entry in a bundle. -/
structure WellFormed [DecidableEq Fact] [DecidableEq Action]
    (bundle : Bundle Fact Action) : Prop where
  rules : ∀ rule, rule ∈ bundle.rules →
    List.Subset rule.premises bundle.declaredFacts ∧
    Verdict.action rule.out ∈ bundle.declaredActions
  incompatibilities : ∀ pair, pair ∈ bundle.incompatibilities →
    pair.left ∈ bundle.declaredActions ∧ pair.right ∈ bundle.declaredActions
  infeasibilities : ∀ entry, entry ∈ bundle.infeasibilities →
    entry.action ∈ bundle.declaredActions ∧
    List.Subset entry.whenFacts bundle.declaredFacts
  exclusions : ∀ group, group ∈ bundle.constraints.exclusionGroups →
    List.Subset group bundle.declaredFacts

/-- No contradictory verdicts are derived in this state. -/
def NoContradictionAt (bundle : Bundle Fact Action) (facts : FactSet Fact) : Prop :=
  ∀ action,
    ¬ (Derive bundle.rules facts (.Obligated action) ∧
       Derive bundle.rules facts (.Rejected action)) ∧
    ¬ (Derive bundle.rules facts (.Allowed action) ∧
       Derive bundle.rules facts (.Rejected action))

/-- No incompatible pair of actions is obligated in this state. -/
def NoIncompatibleObligationsAt
    (bundle : Bundle Fact Action) (facts : FactSet Fact) : Prop :=
  ¬ ∃ left right,
    Derive bundle.rules facts (.Obligated left) ∧
    Derive bundle.rules facts (.Obligated right) ∧
    bundle.Incompatible left right

/-- Every derived obligation remains feasible in this state. -/
def OughtImpliesCanAt (bundle : Bundle Fact Action) (facts : FactSet Fact) : Prop :=
  ∀ action, Derive bundle.rules facts (.Obligated action) →
    ¬ bundle.Infeasible action facts

/-- The three safety requirements at one admissible fact state. -/
structure StateSafety (bundle : Bundle Fact Action) (facts : FactSet Fact) : Prop where
  noContradiction : NoContradictionAt bundle facts
  noIncompatibleObligations : NoIncompatibleObligationsAt bundle facts
  oughtImpliesCan : OughtImpliesCanAt bundle facts

/--
The unified package contract: structurally valid data and all safety
requirements for every admissible state in the declared fact universe.
-/
structure ContractHolds [DecidableEq Fact] [DecidableEq Action]
    (bundle : Bundle Fact Action) : Prop where
  wellFormed : WellFormed bundle
  safe : ∀ facts, bundle.Admissible facts → StateSafety bundle facts

end MatCli.Verification
