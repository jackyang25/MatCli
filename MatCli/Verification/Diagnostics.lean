/-
  MatCli.Verification.Diagnostics

  Stable, typed diagnostics for programmatic consumers. Findings carry concrete
  witnesses; display strings and JSON encoding belong to the artifact boundary.
-/
import MatCli.Verification.Contract

namespace MatCli.Verification

open MatCli.Types
open MatCli.Derivation

universe u v
variable {Fact : Type u} {Action : Type v}

/-- Schema version shared by the typed report and its JSON projection. -/
def reportSchemaVersion : String := "1.0"

/-- The contract section responsible for a finding. -/
inductive Check where
  | wellFormed
  | noContradiction
  | noIncompatibleObligations
  | oughtImpliesCan
deriving DecidableEq, Repr

/-- Machine-readable severity. Only errors affect the current contract. -/
inductive Severity where
  | error
  | warning
deriving DecidableEq, Repr

/-- Which positive verdict participates in a contradiction. -/
inductive ContradictionKind where
  | obligatedRejected
  | allowedRejected
deriving DecidableEq, Repr

/-- Stable external reference category. -/
inductive EntryKind where
  | rule
  | incompatibility
  | infeasibility
  | exclusion
deriving DecidableEq, Repr

/-- A stable reference rendered to consumer-facing reports. -/
structure EntryRef where
  kind : EntryKind
  index : Option Nat := none
  id : Option String := none
  source : Option String := none
deriving Repr

/-- A rule is active evidence for a particular derived verdict. -/
def RuleSupports
    (bundle : Bundle Fact Action) (facts : FactSet Fact)
    (verdict : Verdict Action) (rule : Rule Fact Action) : Prop :=
  rule ∈ bundle.rules ∧ Fires rule facts ∧ ¬ Shadowed bundle.rules facts rule ∧
    rule.out = verdict

/-- A nonempty collection of active rules supports the verdict. -/
def RulesSupport
    (bundle : Bundle Fact Action) (facts : FactSet Fact)
    (verdict : Verdict Action) (rules : List (Rule Fact Action)) : Prop :=
  rules ≠ [] ∧ ∀ rule, rule ∈ rules → RuleSupports bundle facts verdict rule

/--
Structured verification evidence. Constructors are intentionally specific so
consumers never need to parse messages or inspect unrelated optional fields.
-/
inductive Finding (Fact : Type u) (Action : Type v) where
  /-- Defensive category-level witness used only if a failed check has no detail. -/
  | checkFailure (check : Check)
  | undeclaredRuleFact
      (ruleIndex : Nat) (rule : Rule Fact Action) (fact : Fact)
  | undeclaredRuleAction
      (ruleIndex : Nat) (rule : Rule Fact Action) (action : Action)
  | undeclaredIncompatibilityAction
      (entryIndex : Nat) (entry : IncompatiblePair Action) (action : Action)
  | undeclaredInfeasibilityFact
      (entryIndex : Nat) (entry : InfeasibleWhen Fact Action) (fact : Fact)
  | undeclaredInfeasibilityAction
      (entryIndex : Nat) (entry : InfeasibleWhen Fact Action) (action : Action)
  | undeclaredExclusionFact
      (groupIndex : Nat) (group : List Fact) (fact : Fact)
  | contradictoryVerdicts
      (facts : FactSet Fact) (action : Action) (kind : ContradictionKind)
      (positiveRules rejectedRules : List (Rule Fact Action))
  | incompatibleObligations
      (facts : FactSet Fact) (left right : Action)
      (leftRules rightRules : List (Rule Fact Action))
      (entryIndex : Nat) (entry : IncompatiblePair Action)
  | infeasibleObligation
      (facts : FactSet Fact) (action : Action)
      (rules : List (Rule Fact Action))
      (entryIndex : Nat) (entry : InfeasibleWhen Fact Action)
deriving Repr

def Finding.check : Finding Fact Action → Check
  | .checkFailure check => check
  | .undeclaredRuleFact ..
  | .undeclaredRuleAction ..
  | .undeclaredIncompatibilityAction ..
  | .undeclaredInfeasibilityFact ..
  | .undeclaredInfeasibilityAction ..
  | .undeclaredExclusionFact .. => .wellFormed
  | .contradictoryVerdicts .. => .noContradiction
  | .incompatibleObligations .. => .noIncompatibleObligations
  | .infeasibleObligation .. => .oughtImpliesCan

def Finding.severity (_ : Finding Fact Action) : Severity := .error

/-- Stable finding code for JSON, UI routing, and suppression policies. -/
def Finding.code : Finding Fact Action → String
  | .checkFailure .wellFormed => "well_formed_failed"
  | .checkFailure .noContradiction => "no_contradiction_failed"
  | .checkFailure .noIncompatibleObligations => "no_incompatible_obligations_failed"
  | .checkFailure .oughtImpliesCan => "ought_implies_can_failed"
  | .undeclaredRuleFact .. => "undeclared_rule_fact"
  | .undeclaredRuleAction .. => "undeclared_rule_action"
  | .undeclaredIncompatibilityAction .. => "undeclared_incompatibility_action"
  | .undeclaredInfeasibilityFact .. => "undeclared_infeasibility_fact"
  | .undeclaredInfeasibilityAction .. => "undeclared_infeasibility_action"
  | .undeclaredExclusionFact .. => "undeclared_exclusion_fact"
  | .contradictoryVerdicts .. => "contradictory_verdicts"
  | .incompatibleObligations .. => "incompatible_obligations"
  | .infeasibleObligation .. => "infeasible_obligation"

/-- The precise Prop-level statement witnessed by a finding. -/
def Finding.DescribesViolation [DecidableEq Fact] [DecidableEq Action]
    (bundle : Bundle Fact Action) : Finding Fact Action → Prop
  | .checkFailure .wellFormed => ¬ WellFormed bundle
  | .checkFailure .noContradiction =>
      ¬ ∀ facts, bundle.Admissible facts → NoContradictionAt bundle facts
  | .checkFailure .noIncompatibleObligations =>
      ¬ ∀ facts, bundle.Admissible facts →
        NoIncompatibleObligationsAt bundle facts
  | .checkFailure .oughtImpliesCan =>
      ¬ ∀ facts, bundle.Admissible facts → OughtImpliesCanAt bundle facts
  | .undeclaredRuleFact _ rule fact =>
      rule ∈ bundle.rules ∧ fact ∈ rule.premises ∧ fact ∉ bundle.declaredFacts
  | .undeclaredRuleAction _ rule action =>
      rule ∈ bundle.rules ∧ Verdict.action rule.out = action ∧
        action ∉ bundle.declaredActions
  | .undeclaredIncompatibilityAction _ entry action =>
      entry ∈ bundle.incompatibilities ∧
        (entry.left = action ∨ entry.right = action) ∧
        action ∉ bundle.declaredActions
  | .undeclaredInfeasibilityFact _ entry fact =>
      entry ∈ bundle.infeasibilities ∧ fact ∈ entry.whenFacts ∧
        fact ∉ bundle.declaredFacts
  | .undeclaredInfeasibilityAction _ entry action =>
      entry ∈ bundle.infeasibilities ∧ entry.action = action ∧
        action ∉ bundle.declaredActions
  | .undeclaredExclusionFact _ group fact =>
      group ∈ bundle.constraints.exclusionGroups ∧ fact ∈ group ∧
        fact ∉ bundle.declaredFacts
  | .contradictoryVerdicts facts action kind positiveRules rejectedRules =>
      bundle.Admissible facts ∧
      (match kind with
       | .obligatedRejected =>
           RulesSupport bundle facts (.Obligated action) positiveRules
       | .allowedRejected =>
           RulesSupport bundle facts (.Allowed action) positiveRules) ∧
      RulesSupport bundle facts (.Rejected action) rejectedRules
  | .incompatibleObligations facts left right leftRules rightRules _ entry =>
      bundle.Admissible facts ∧
      RulesSupport bundle facts (.Obligated left) leftRules ∧
      RulesSupport bundle facts (.Obligated right) rightRules ∧
      entry ∈ bundle.incompatibilities ∧
      ((entry.left = left ∧ entry.right = right) ∨
       (entry.left = right ∧ entry.right = left))
  | .infeasibleObligation facts action rules _ entry =>
      bundle.Admissible facts ∧
      RulesSupport bundle facts (.Obligated action) rules ∧
      entry ∈ bundle.infeasibilities ∧ entry.action = action ∧
      List.Subset entry.whenFacts facts

def EntryRef.ofRule (index : Option Nat) (rule : Rule Fact Action) : EntryRef :=
  { kind := .rule
    index := index
    id := if rule.id.isEmpty then none else some rule.id
    source := rule.source }

end MatCli.Verification
