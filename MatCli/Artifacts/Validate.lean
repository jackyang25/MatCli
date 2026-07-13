/-
  MatCli.Artifacts.Validate

  Well-formedness checks over loaded artifacts, run before verification:
  every referenced fact/action is declared, and every verdict kind is legal.

  These are *structural* lints on the input data. They are distinct from the
  kernel safety invariants (which are about what the ruleset derives); their job
  is to turn silent misconfiguration -- e.g. a table referencing a fact that no
  rule declares -- into a clear, up-front error.

  Pure: no IO. Operates on the JSON schema types from `Schema.lean`.
-/
import MatCli.Artifacts.Schema

namespace MatCli.Artifacts

/-- The four legal verdict kinds. -/
def legalKinds : List String := ["Obligated", "Allowed", "Disallowed", "Rejected"]

/-- `true` when `x` is not present in `declared`. -/
private def missing (declared : List String) (x : String) : Bool :=
  !declared.contains x

/-- Ruleset errors: illegal verdict kinds, and undeclared output actions or premise facts. -/
def validateRuleset (rs : RulesetJson) : List String :=
  rs.rules.foldl (fun errs r =>
    let kindErr : List String :=
      if legalKinds.contains r.out.kind then []
      else [s!"rule '{r.id}': illegal verdict kind '{r.out.kind}' (expected Obligated, Allowed, Disallowed, or Rejected)"]
    let actErr : List String :=
      if missing rs.actions r.out.action then
        [s!"rule '{r.id}': output action '{r.out.action}' is not declared in `actions`"]
      else []
    let premErrs : List String :=
      r.premises.foldl (fun es f =>
        if missing rs.facts f then
          es ++ [s!"rule '{r.id}': premise fact '{f}' is not declared in `facts`"]
        else es) ([] : List String)
    errs ++ kindErr ++ actErr ++ premErrs) ([] : List String)

/-- Incompatibility-table errors: pairs referencing actions not declared in the ruleset. -/
def validateIncompat (rs : RulesetJson) (inc : IncompatibilityJson) : List String :=
  inc.pairs.foldl (fun errs p =>
    let aErr : List String :=
      if missing rs.actions p.a then [s!"incompatibility pair: action '{p.a}' is not declared in `actions`"] else []
    let bErr : List String :=
      if missing rs.actions p.b then [s!"incompatibility pair: action '{p.b}' is not declared in `actions`"] else []
    errs ++ aErr ++ bErr) ([] : List String)

/-- Infeasibility-table errors: entries referencing undeclared actions or premise facts. -/
def validateInfeasible (rs : RulesetJson) (inf : InfeasibilityJson) : List String :=
  inf.entries.foldl (fun errs e =>
    let aErr : List String :=
      if missing rs.actions e.action then [s!"infeasibility entry: action '{e.action}' is not declared in `actions`"] else []
    let pErrs : List String :=
      e.premises.foldl (fun es f =>
        if missing rs.facts f then
          es ++ [s!"infeasibility entry for '{e.action}': premise fact '{f}' is not declared in `facts`"]
        else es) ([] : List String)
    errs ++ aErr ++ pErrs) ([] : List String)

/-- Fact-exclusion-table errors: group members not declared in the ruleset's facts. -/
def validateExclusions (rs : RulesetJson) (fe : FactExclusionsJson) : List String :=
  fe.groups.foldl (fun errs g =>
    errs ++ g.facts.foldl (fun es f =>
      if missing rs.facts f then
        es ++ [s!"fact-exclusion group: fact '{f}' is not declared in `facts`"]
      else es) ([] : List String)) ([] : List String)

/-- All well-formedness errors across the four artifacts (empty means well-formed). -/
def validateAll (rs : RulesetJson) (inc : IncompatibilityJson)
    (inf : InfeasibilityJson) (fe : FactExclusionsJson) : List String :=
  validateRuleset rs ++ validateIncompat rs inc ++ validateInfeasible rs inf ++ validateExclusions rs fe

end MatCli.Artifacts
