/-
  MatCli.Verification.Checker

  The single executable verifier for `Verification.Bundle`. It enumerates every
  declared fact combination, removes states forbidden by exclusions, and
  returns one report covering structural validity and all safety requirements.
-/
import Std
import MatCli.Verification.Contract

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

/-- One stable result value for library and CLI consumers. -/
structure Report where
  wellFormed : Bool
  noContradiction : Bool
  noIncompatibleObligations : Bool
  oughtImpliesCan : Bool
  statesChecked : Nat
deriving Repr

def Report.passed (report : Report) : Bool :=
  report.wellFormed && report.noContradiction &&
  report.noIncompatibleObligations && report.oughtImpliesCan

/-- Verify one complete bundle. This is the package's sole checking entry point. -/
def verify (bundle : Bundle Fact Action) : Report :=
  let states := admissibleStates bundle
  { wellFormed := wellFormedB bundle
    noContradiction := states.all (fun facts =>
      noContradictionB bundle.declaredActions
        (derivedVerdicts bundle.rules facts))
    noIncompatibleObligations := states.all (fun facts =>
      noIncompatibleObligationsB bundle
        (derivedVerdicts bundle.rules facts))
    oughtImpliesCan := states.all (fun facts =>
      oughtImpliesCanB bundle facts
        (derivedVerdicts bundle.rules facts))
    statesChecked := states.length }

end MatCli.Verification
