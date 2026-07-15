/-
  MatCli.Artifacts.Bundle

  The sole JSON adapter for verification. Four versioned artifacts are loaded
  into one `Verification.Bundle`; all semantic checking happens after this
  boundary in the pure verified package.
-/
import Lean.Data.Json
import MatCli.Artifacts.Schema
import MatCli.Verification.Contract

namespace MatCli.Artifacts

open Lean
open MatCli.Types
open MatCli.Verification

/-- Files comprising one verification input. -/
structure Paths where
  rules : System.FilePath
  incompatibilities : System.FilePath
  infeasibilities : System.FilePath
  exclusions : Option System.FilePath := none

/-- Non-semantic ruleset metadata retained for reporting. -/
structure Metadata where
  version : String
  domain : String
deriving Repr

/-- A loaded verification bundle and its display metadata. -/
structure LoadedBundle where
  metadata : Metadata
  bundle : Verification.Bundle String String

def parseJsonFile (α : Type) [FromJson α] (path : System.FilePath) : IO α := do
  let source ← IO.FS.readFile path
  let json ←
    match Json.parse source with
    | .ok value => pure value
    | .error message =>
        throw <| IO.userError s!"JSON parse error in {path}: {message}"
  match fromJson? json with
  | .ok value => pure value
  | .error message =>
      throw <| IO.userError s!"JSON schema error in {path}: {message}"

def verdictFromJson (verdict : VerdictJson) : Except String (Verdict String) :=
  match verdict.kind with
  | "Obligated" => .ok (.Obligated verdict.action)
  | "Allowed" => .ok (.Allowed verdict.action)
  | "Disallowed" => .ok (.Disallowed verdict.action)
  | "Rejected" => .ok (.Rejected verdict.action)
  | other => .error s!"unknown verdict kind '{other}'"

def ruleFromJson (rule : RuleJson) : Except String (Rule String String) := do
  let verdict ← verdictFromJson rule.out
  pure { premises := rule.premises, out := verdict }

/-- Convert parsed artifacts into the single semantic verification value. -/
def buildBundle
    (ruleset : RulesetJson)
    (incompatibilities : IncompatibilityJson)
    (infeasibilities : InfeasibilityJson)
    (exclusions : FactExclusionsJson) : Except String LoadedBundle := do
  let rules ← ruleset.rules.mapM ruleFromJson
  let bundle : Verification.Bundle String String :=
    { declaredFacts := ruleset.facts
      declaredActions := ruleset.actions
      rules := rules
      constraints :=
        { exclusionGroups := exclusions.groups.map (fun group => group.facts) }
      incompatibilities := incompatibilities.pairs.map (fun pair =>
        { left := pair.a, right := pair.b })
      infeasibilities := infeasibilities.entries.map (fun entry =>
        { action := entry.action, whenFacts := entry.premises }) }
  pure
    { metadata := { version := ruleset.version, domain := ruleset.domain }
      bundle := bundle }

/-- Load all artifacts through one IO entry point. -/
def loadBundle (paths : Paths) : IO LoadedBundle := do
  let ruleset ← parseJsonFile RulesetJson paths.rules
  let incompatibilities ← parseJsonFile IncompatibilityJson paths.incompatibilities
  let infeasibilities ← parseJsonFile InfeasibilityJson paths.infeasibilities
  let exclusions ←
    match paths.exclusions with
    | some path => parseJsonFile FactExclusionsJson path
    | none => pure ({ groups := [] } : FactExclusionsJson)
  match buildBundle ruleset incompatibilities infeasibilities exclusions with
  | .ok loaded => pure loaded
  | .error message => throw <| IO.userError s!"artifact conversion error: {message}"

end MatCli.Artifacts
