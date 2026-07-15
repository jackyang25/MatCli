/-
  MatCli.Verification.Checker

  The single executable verifier for `Verification.Bundle`. It enumerates every
  declared fact combination, removes states forbidden by exclusions, and
  returns one report covering structural validity and all safety requirements.
-/
import Std
import MatCli.Verification.Diagnostics

namespace MatCli.Verification

open MatCli.Types

universe u v
variable {Fact : Type u} {Action : Type v}
  [DecidableEq Fact] [DecidableEq Action]

def memB {α : Type _} [DecidableEq α] (value : α) (values : List α) : Bool :=
  values.any (fun candidate => decide (candidate = value))

def subsetB {α : Type _} [DecidableEq α] (left right : List α) : Bool :=
  left.all (fun value => memB value right)

def strictSubsetB {α : Type _} [DecidableEq α] (left right : List α) : Bool :=
  subsetB left right && !(subsetB right left)

/-- Every subset of a finite list. Duplicate declarations only duplicate work. -/
def allSubsets : List α → List (List α)
  | [] => [[]]
  | value :: rest =>
      let subsets := allSubsets rest
      subsets ++ subsets.map (value :: ·)

def respectsGroupB (group : List Fact) (facts : FactSet Fact) : Bool :=
  decide ((group.eraseDups.filter (fun fact => memB fact facts)).length ≤ 1)

def validFactsB (constraints : FactConstraints Fact) (facts : FactSet Fact) : Bool :=
  constraints.exclusionGroups.all (fun group => respectsGroupB group facts)

def incompatibleB (bundle : Bundle Fact Action) (left right : Action) : Bool :=
  bundle.incompatibilities.any (fun pair =>
    decide ((pair.left = left ∧ pair.right = right) ∨
      (pair.left = right ∧ pair.right = left)))

def infeasibleB (bundle : Bundle Fact Action)
    (action : Action) (facts : FactSet Fact) : Bool :=
  bundle.infeasibilities.any (fun entry =>
    decide (entry.action = action) && subsetB entry.whenFacts facts)

def sameActionB (left right : Verdict Action) : Bool :=
  decide (Verdict.action left = Verdict.action right)

def conflictingB : Verdict Action → Verdict Action → Bool
  | .Obligated left, .Rejected right => decide (left = right)
  | .Rejected left, .Obligated right => decide (left = right)
  | .Allowed left, .Rejected right => decide (left = right)
  | .Rejected left, .Allowed right => decide (left = right)
  | _, _ => false

def firesB (rule : Rule Fact Action) (facts : FactSet Fact) : Bool :=
  subsetB rule.premises facts

def shadowedB (rules : List (Rule Fact Action))
    (facts : FactSet Fact) (rule : Rule Fact Action) : Bool :=
  if firesB rule facts then
    rules.any (fun stronger =>
      firesB stronger facts &&
      sameActionB rule.out stronger.out &&
      strictSubsetB rule.premises stronger.premises &&
      conflictingB rule.out stronger.out)
  else false

/-- Executable derived verdicts for one fact state. -/
def derivedVerdicts (rules : List (Rule Fact Action))
    (facts : FactSet Fact) : List (Verdict Action) :=
  (rules.filter (fun rule => firesB rule facts && !(shadowedB rules facts rule))).map
    (fun rule => rule.out)

def noContradictionB (actions : List Action) (derived : List (Verdict Action)) : Bool :=
  actions.all (fun action =>
    !(memB (.Obligated action) derived && memB (.Rejected action) derived) &&
    !(memB (.Allowed action) derived && memB (.Rejected action) derived))

def noIncompatibleObligationsB (bundle : Bundle Fact Action)
    (derived : List (Verdict Action)) : Bool :=
  let obligated := bundle.declaredActions.filter (fun action =>
    memB (.Obligated action) derived)
  !(obligated.any (fun left => obligated.any (fun right =>
    incompatibleB bundle left right)))

def oughtImpliesCanB (bundle : Bundle Fact Action)
    (facts : FactSet Fact) (derived : List (Verdict Action)) : Bool :=
  bundle.declaredActions.all (fun action =>
    if memB (.Obligated action) derived then
      !(infeasibleB bundle action facts)
    else true)

def wellFormedB (bundle : Bundle Fact Action) : Bool :=
  bundle.rules.all (fun rule =>
    subsetB rule.premises bundle.declaredFacts &&
    memB (Verdict.action rule.out) bundle.declaredActions) &&
  bundle.incompatibilities.all (fun pair =>
    memB pair.left bundle.declaredActions &&
    memB pair.right bundle.declaredActions) &&
  bundle.infeasibilities.all (fun entry =>
    memB entry.action bundle.declaredActions &&
    subsetB entry.whenFacts bundle.declaredFacts) &&
  bundle.constraints.exclusionGroups.all (fun group =>
    subsetB group bundle.declaredFacts)

/-- All canonical admissible states checked by `verify`. -/
def admissibleStates (bundle : Bundle Fact Action) : List (FactSet Fact) :=
  (allSubsets bundle.declaredFacts).filter (validFactsB bundle.constraints)

/-- A value paired with its stable position in an input list. -/
structure Indexed (α : Type _) where
  index : Nat
  value : α

def enumerateFrom (start : Nat) : List α → List (Indexed α)
  | [] => []
  | value :: rest => { index := start, value := value } :: enumerateFrom (start + 1) rest

def enumerate (values : List α) : List (Indexed α) :=
  enumerateFrom 0 values

def activeRules (rules : List (Rule Fact Action))
    (facts : FactSet Fact) : List (Rule Fact Action) :=
  rules.filter (fun rule => firesB rule facts && !(shadowedB rules facts rule))

def supportingRules (rules : List (Rule Fact Action))
    (facts : FactSet Fact) (verdict : Verdict Action) : List (Rule Fact Action) :=
  (activeRules rules facts).filter (fun rule => decide (rule.out = verdict))

def missingValues (values declared : List Fact) : List Fact :=
  values.filter (fun value => !(memB value declared))

def ruleFindings (bundle : Bundle Fact Action)
    (indexed : Indexed (Rule Fact Action)) : List (Finding Fact Action) :=
  let rule := indexed.value
  let facts := (missingValues rule.premises bundle.declaredFacts).map
    (fun fact => Finding.undeclaredRuleFact indexed.index rule fact)
  let action := Verdict.action rule.out
  let actions := if memB action bundle.declaredActions then [] else
    [Finding.undeclaredRuleAction indexed.index rule action]
  facts ++ actions

def incompatibleEntryFindings (bundle : Bundle Fact Action)
    (indexed : Indexed (IncompatiblePair Action)) : List (Finding Fact Action) :=
  let entry := indexed.value
  let left := if memB entry.left bundle.declaredActions then [] else
    [Finding.undeclaredIncompatibilityAction indexed.index entry entry.left]
  let right := if memB entry.right bundle.declaredActions ||
      decide (entry.right = entry.left) then [] else
    [Finding.undeclaredIncompatibilityAction indexed.index entry entry.right]
  left ++ right

def infeasibleEntryFindings (bundle : Bundle Fact Action)
    (indexed : Indexed (InfeasibleWhen Fact Action)) : List (Finding Fact Action) :=
  let entry := indexed.value
  let facts := (missingValues entry.whenFacts bundle.declaredFacts).map
    (fun fact => Finding.undeclaredInfeasibilityFact indexed.index entry fact)
  let actions := if memB entry.action bundle.declaredActions then [] else
    [Finding.undeclaredInfeasibilityAction indexed.index entry entry.action]
  facts ++ actions

def exclusionFindings (bundle : Bundle Fact Action)
    (indexed : Indexed (List Fact)) : List (Finding Fact Action) :=
  (missingValues indexed.value bundle.declaredFacts).map
    (fun fact => Finding.undeclaredExclusionFact indexed.index indexed.value fact)

def structuralFindings (bundle : Bundle Fact Action) : List (Finding Fact Action) :=
  (enumerate bundle.rules).flatMap (ruleFindings bundle) ++
  (enumerate bundle.incompatibilities).flatMap (incompatibleEntryFindings bundle) ++
  (enumerate bundle.infeasibilities).flatMap (infeasibleEntryFindings bundle) ++
  (enumerate bundle.constraints.exclusionGroups).flatMap (exclusionFindings bundle)

def contradictionFindings (bundle : Bundle Fact Action)
    (facts : FactSet Fact) : List (Finding Fact Action) :=
  let derived := derivedVerdicts bundle.rules facts
  bundle.declaredActions.flatMap (fun action =>
    let rejected := memB (.Rejected action) derived
    let obligatedFinding :=
      if memB (.Obligated action) derived && rejected then
        [Finding.contradictoryVerdicts facts action .obligatedRejected
          (supportingRules bundle.rules facts (.Obligated action))
          (supportingRules bundle.rules facts (.Rejected action))]
      else []
    let allowedFinding :=
      if memB (.Allowed action) derived && rejected then
        [Finding.contradictoryVerdicts facts action .allowedRejected
          (supportingRules bundle.rules facts (.Allowed action))
          (supportingRules bundle.rules facts (.Rejected action))]
      else []
    obligatedFinding ++ allowedFinding)

def incompatibilityFindings (bundle : Bundle Fact Action)
    (facts : FactSet Fact) : List (Finding Fact Action) :=
  let derived := derivedVerdicts bundle.rules facts
  (enumerate bundle.incompatibilities).flatMap (fun indexed =>
    let entry := indexed.value
    if memB (.Obligated entry.left) derived &&
        memB (.Obligated entry.right) derived then
      [Finding.incompatibleObligations facts entry.left entry.right
        (supportingRules bundle.rules facts (.Obligated entry.left))
        (supportingRules bundle.rules facts (.Obligated entry.right))
        indexed.index entry]
    else [])

def infeasibilityFindings (bundle : Bundle Fact Action)
    (facts : FactSet Fact) : List (Finding Fact Action) :=
  let derived := derivedVerdicts bundle.rules facts
  (enumerate bundle.infeasibilities).flatMap (fun indexed =>
    let entry := indexed.value
    if memB (.Obligated entry.action) derived && subsetB entry.whenFacts facts then
      [Finding.infeasibleObligation facts entry.action
        (supportingRules bundle.rules facts (.Obligated entry.action))
        indexed.index entry]
    else [])

def contradictionFindingsForStates (bundle : Bundle Fact Action)
    (states : List (FactSet Fact)) : List (Finding Fact Action) :=
  states.flatMap (contradictionFindings bundle)

def incompatibilityFindingsForStates (bundle : Bundle Fact Action)
    (states : List (FactSet Fact)) : List (Finding Fact Action) :=
  states.flatMap (incompatibilityFindings bundle)

def infeasibilityFindingsForStates (bundle : Bundle Fact Action)
    (states : List (FactSet Fact)) : List (Finding Fact Action) :=
  states.flatMap (infeasibilityFindings bundle)

def safetyFindings (bundle : Bundle Fact Action)
    (states : List (FactSet Fact)) : List (Finding Fact Action) :=
  contradictionFindingsForStates bundle states ++
  incompatibilityFindingsForStates bundle states ++
  infeasibilityFindingsForStates bundle states

/-- Ensure every failed check has at least one machine-readable finding. -/
def ensureFindings (check : Check) (passed : Bool)
    (findings : List (Finding Fact Action)) : List (Finding Fact Action) :=
  if passed then
    findings
  else if findings.isEmpty then
    [.checkFailure check]
  else
    findings

/-- Maximum findings retained in the default report. All checks still run. -/
def findingLimit : Nat := 100

/-- One stable result value for library and CLI consumers. -/
structure Report (Fact : Type u) (Action : Type v) where
  schemaVersion : String := reportSchemaVersion
  wellFormed : Bool
  noContradiction : Bool
  noIncompatibleObligations : Bool
  oughtImpliesCan : Bool
  statesChecked : Nat
  findings : List (Finding Fact Action)
  findingCount : Nat
  truncated : Bool
deriving Repr

def Report.passed (report : Report Fact Action) : Bool :=
  report.wellFormed && report.noContradiction &&
  report.noIncompatibleObligations && report.oughtImpliesCan

/-- Verify one complete bundle. This is the package's sole checking entry point. -/
def verify (bundle : Bundle Fact Action) : Report Fact Action :=
  let states := admissibleStates bundle
  let wellFormed := wellFormedB bundle
  let noContradiction := states.all (fun facts =>
      noContradictionB bundle.declaredActions
        (derivedVerdicts bundle.rules facts))
  let noIncompatibleObligations := states.all (fun facts =>
      noIncompatibleObligationsB bundle
        (derivedVerdicts bundle.rules facts))
  let oughtImpliesCan := states.all (fun facts =>
      oughtImpliesCanB bundle facts
        (derivedVerdicts bundle.rules facts))
  let allFindings :=
    ensureFindings .wellFormed wellFormed (structuralFindings bundle) ++
    ensureFindings .noContradiction noContradiction
      (contradictionFindingsForStates bundle states) ++
    ensureFindings .noIncompatibleObligations noIncompatibleObligations
      (incompatibilityFindingsForStates bundle states) ++
    ensureFindings .oughtImpliesCan oughtImpliesCan
      (infeasibilityFindingsForStates bundle states)
  { wellFormed := wellFormed
    noContradiction := noContradiction
    noIncompatibleObligations := noIncompatibleObligations
    oughtImpliesCan := oughtImpliesCan
    statesChecked := states.length
    findings := allFindings.take findingLimit
    findingCount := allFindings.length
    truncated := decide (findingLimit < allFindings.length) }

end MatCli.Verification
