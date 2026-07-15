import MatCli
import MatCli.Artifacts

open Lean
open MatCli.Types
open MatCli.Verification
open MatCli.Artifacts

def examplePaths : Paths :=
  { rules := "data/example/rules.json"
    incompatibilities := "data/example/incompatible.json"
    infeasibilities := "data/example/infeasible.json"
    exclusions := some "data/example/fact-exclusions.json" }

def malformedPaths : Paths :=
  { rules := "data/malformed/rules.json"
    incompatibilities := "data/malformed/incompatible.json"
    infeasibilities := "data/malformed/infeasible.json"
    exclusions := some "data/malformed/fact-exclusions.json" }

def failTest {α : Type} (message : String) : IO α :=
  throw <| IO.userError message

def assertTrue (condition : Bool) (message : String) : IO Unit :=
  if condition then pure () else failTest message

def requireExcept {α : Type} (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error message => failTest message

def requireSome {α : Type} (value : Option α) (message : String) : IO α :=
  match value with
  | some value => pure value
  | none => failTest message

def loadOrFail (paths : Paths) : IO LoadedBundle := do
  match (← loadBundle paths) with
  | .ok loaded => pure loaded
  | .error error => failTest (renderLoadError error)

def jsonField (json : Json) (name : String) : IO Json :=
  requireExcept (json.getObjVal? name)

def jsonStringField (json : Json) (name : String) : IO String := do
  let value ← jsonField json name
  requireExcept value.getStr?

def artifactMetadata (domain : String) : Metadata :=
  { domain := domain
    rules := { version := artifactSchemaVersion }
    incompatibilities := { version := artifactSchemaVersion }
    infeasibilities := { version := artifactSchemaVersion }
    exclusions := { version := artifactSchemaVersion } }

def negativeBundle : Bundle String String :=
  { declaredFacts := ["P"]
    declaredActions := ["A", "B"]
    rules :=
      [ { id := "R-OBL-A", source := some "policy:1", premises := ["P"],
          out := .Obligated "A" }
      , { id := "R-REJ-A", source := some "policy:2", premises := ["P"],
          out := .Rejected "A" }
      , { id := "R-OBL-B", source := some "policy:3", premises := ["P"],
          out := .Obligated "B" }
      ]
    constraints := { exclusionGroups := [] }
    incompatibilities := [{ left := "A", right := "B" }]
    infeasibilities := [{ action := "A", whenFacts := ["P"] }] }

def negativeLoaded : LoadedBundle :=
  { metadata := artifactMetadata "negative-test"
    bundle := negativeBundle }

def testPassingReport : IO Unit := do
  let loaded ← loadOrFail examplePaths
  let result := verifyLoaded loaded
  assertTrue result.report.passed "example report did not pass"
  assertTrue (decide (result.report.statesChecked = 12))
    "example state count changed"
  assertTrue result.report.findings.isEmpty "passing report contains findings"

  let json := reportToJson result
  assertTrue (decide ((← jsonStringField json "status") = "passed"))
    "JSON status is not passed"
  let input ← jsonField json "input"
  let artifacts ← jsonField input "artifacts"
  let rules ← jsonField artifacts "rules"
  assertTrue
    (decide ((← jsonStringField rules "origin") = "data/example/rules.json"))
    "rules origin was not preserved"

def testStructuralFindings : IO Unit := do
  let loaded ← loadOrFail malformedPaths
  let report := (verifyLoaded loaded).report
  assertTrue (!report.wellFormed) "malformed fixture passed well-formedness"
  assertTrue (decide (report.findingCount = 6))
    "malformed finding count changed"
  let codes := report.findings.map Finding.code
  assertTrue (codes.contains "undeclared_rule_fact")
    "missing undeclared rule fact finding"
  assertTrue (codes.contains "undeclared_exclusion_fact")
    "missing undeclared exclusion fact finding"

def testSafetyFindings : IO Unit := do
  let result := verifyLoaded negativeLoaded
  let report := result.report
  assertTrue report.wellFormed "negative fixture is not structurally valid"
  assertTrue (!report.noContradiction) "contradiction was not detected"
  assertTrue (!report.noIncompatibleObligations)
    "incompatible obligations were not detected"
  assertTrue (!report.oughtImpliesCan) "infeasible obligation was not detected"
  assertTrue (decide (report.findingCount = 3))
    "negative finding count changed"

  let codes := report.findings.map Finding.code
  assertTrue (codes.contains "contradictory_verdicts")
    "missing contradiction finding"
  assertTrue (codes.contains "incompatible_obligations")
    "missing incompatibility finding"
  assertTrue (codes.contains "infeasible_obligation")
    "missing infeasibility finding"

  let json := reportToJson result
  let findingsJson ← jsonField json "findings"
  let findings ← requireExcept findingsJson.getArr?
  let first ← requireSome (findings.get? 0) "JSON findings are empty"
  let evidence ← jsonField first "evidence"
  let positiveRulesJson ← jsonField evidence "positiveRules"
  let positiveRules ← requireExcept positiveRulesJson.getArr?
  let rule ← requireSome (positiveRules.get? 0) "positive rule evidence is empty"
  assertTrue (decide ((← jsonStringField rule "id") = "R-OBL-A"))
    "rule ID provenance changed"
  assertTrue (decide ((← jsonStringField rule "pointer") = "/rules/0"))
    "rule pointer provenance changed"

def testTypedLoadErrors : IO Unit := do
  let missingPaths : Paths :=
    { examplePaths with rules := "/private/tmp/matcli-file-that-does-not-exist.json" }
  match (← loadBundle missingPaths) with
  | .ok _ => failTest "missing file unexpectedly loaded"
  | .error error =>
      assertTrue (decide (error.code = .read)) "read error code changed"
      assertTrue (decide (error.artifact = .rules)) "read artifact changed"

  let ruleset : RulesetJson := { version := "2.0", domain := "future" }
  let incompatibilities : IncompatibilityJson :=
    { version := artifactSchemaVersion }
  let infeasibilities : InfeasibilityJson :=
    { version := artifactSchemaVersion }
  let exclusions : FactExclusionsJson := { version := artifactSchemaVersion }
  match buildBundle ruleset incompatibilities infeasibilities exclusions with
  | .ok _ => failTest "unsupported artifact version unexpectedly loaded"
  | .error error =>
      assertTrue (decide (error.code = .unsupportedVersion))
        "unsupported-version error code changed"

def runTests : IO Unit := do
  testPassingReport
  testStructuralFindings
  testSafetyFindings
  testTypedLoadErrors

def main : IO UInt32 := do
  try
    runTests
    IO.println "PASS MatCli integration tests"
    pure 0
  catch error =>
    IO.eprintln s!"FAIL MatCli integration tests: {error}"
    pure 1
