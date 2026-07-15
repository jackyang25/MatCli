/-
  MatCli.Artifacts.Report

  Stable JSON and concise text projection for the typed verification result.
  This is presentation-only: it performs no semantic checking.
-/
import Lean.Data.Json
import MatCli.Artifacts.Bundle
import MatCli.Verification.Checker

namespace MatCli.Artifacts

open Lean
open MatCli.Types
open MatCli.Verification

/--
A loaded input and its exact verification report. The equality field prevents
callers from pairing provenance metadata with a report from another bundle.
-/
structure VerificationResult where
  loaded : LoadedBundle
  report : Report String String
  report_eq : report = verify loaded.bundle

def verifyLoaded (loaded : LoadedBundle) : VerificationResult :=
  { loaded := loaded
    report := verify loaded.bundle
    report_eq := rfl }

private def optionStringJson : Option String → Json
  | some value => .str value
  | none => .null

private def optionNatJson : Option Nat → Json
  | some value => toJson value
  | none => .null

private def stringsJson (values : List String) : Json :=
  .arr (values.map Json.str).toArray

private def checkName : Check → String
  | .wellFormed => "wellFormed"
  | .noContradiction => "noContradiction"
  | .noIncompatibleObligations => "noIncompatibleObligations"
  | .oughtImpliesCan => "oughtImpliesCan"

private def severityName : Severity → String
  | .error => "error"
  | .warning => "warning"

private def entryKindName : EntryKind → String
  | .rule => "rule"
  | .incompatibility => "incompatibility"
  | .infeasibility => "infeasibility"
  | .exclusion => "exclusion"

private def contradictionKindName : ContradictionKind → String
  | .obligatedRejected => "obligatedRejected"
  | .allowedRejected => "allowedRejected"

private def entryRefJson (reference : EntryRef) : Json :=
  let pointer := reference.index.map (fun index =>
    match reference.kind with
    | .rule => s!"/rules/{index}"
    | .incompatibility => s!"/pairs/{index}"
    | .infeasibility => s!"/entries/{index}"
    | .exclusion => s!"/groups/{index}")
  Json.mkObj
    [ ("kind", .str (entryKindName reference.kind))
    , ("index", optionNatJson reference.index)
    , ("pointer", optionStringJson pointer)
    , ("id", optionStringJson reference.id)
    , ("source", optionStringJson reference.source)
    ]

private def ruleRef (bundle : Bundle String String)
    (rule : Rule String String) : EntryRef :=
  let index := bundle.rules.findIdx? (fun candidate => decide (candidate = rule))
  EntryRef.ofRule index rule

private def ruleRefsJson (bundle : Bundle String String)
    (rules : List (Rule String String)) : Json :=
  .arr (rules.map (fun rule => entryRefJson (ruleRef bundle rule))).toArray

private def indexedRefJson (kind : EntryKind) (index : Nat) : Json :=
  entryRefJson { kind := kind, index := some index }

private def findingMessage : Finding String String → String
  | .checkFailure check => s!"The {checkName check} check failed."
  | .undeclaredRuleFact _ rule fact =>
      s!"Rule '{rule.id}' references undeclared fact '{fact}'."
  | .undeclaredRuleAction _ rule action =>
      s!"Rule '{rule.id}' references undeclared action '{action}'."
  | .undeclaredIncompatibilityAction index _ action =>
      s!"Incompatibility entry {index} references undeclared action '{action}'."
  | .undeclaredInfeasibilityFact index _ fact =>
      s!"Infeasibility entry {index} references undeclared fact '{fact}'."
  | .undeclaredInfeasibilityAction index _ action =>
      s!"Infeasibility entry {index} references undeclared action '{action}'."
  | .undeclaredExclusionFact index _ fact =>
      s!"Exclusion group {index} references undeclared fact '{fact}'."
  | .contradictoryVerdicts _ action kind _ _ =>
      match kind with
      | .obligatedRejected =>
          s!"Action '{action}' is both obligated and rejected."
      | .allowedRejected =>
          s!"Action '{action}' is both allowed and rejected."
  | .incompatibleObligations _ left right _ _ _ _ =>
      s!"Incompatible actions '{left}' and '{right}' are both obligated."
  | .infeasibleObligation _ action _ _ _ =>
      s!"Infeasible action '{action}' is obligated."

private def findingEvidenceJson (bundle : Bundle String String) :
    Finding String String → Json
  | .checkFailure _ => Json.mkObj []
  | .undeclaredRuleFact index rule fact =>
      Json.mkObj
        [ ("fact", .str fact)
        , ("rule", entryRefJson (EntryRef.ofRule (some index) rule))
        ]
  | .undeclaredRuleAction index rule action =>
      Json.mkObj
        [ ("action", .str action)
        , ("rule", entryRefJson (EntryRef.ofRule (some index) rule))
        ]
  | .undeclaredIncompatibilityAction index entry action =>
      Json.mkObj
        [ ("action", .str action)
        , ("entry", indexedRefJson .incompatibility index)
        , ("pair", Json.mkObj
            [("left", .str entry.left), ("right", .str entry.right)])
        ]
  | .undeclaredInfeasibilityFact index entry fact =>
      Json.mkObj
        [ ("fact", .str fact)
        , ("entry", indexedRefJson .infeasibility index)
        , ("action", .str entry.action)
        , ("whenFacts", stringsJson entry.whenFacts)
        ]
  | .undeclaredInfeasibilityAction index entry action =>
      Json.mkObj
        [ ("action", .str action)
        , ("entry", indexedRefJson .infeasibility index)
        , ("whenFacts", stringsJson entry.whenFacts)
        ]
  | .undeclaredExclusionFact index group fact =>
      Json.mkObj
        [ ("fact", .str fact)
        , ("entry", indexedRefJson .exclusion index)
        , ("group", stringsJson group)
        ]
  | .contradictoryVerdicts facts action kind positiveRules rejectedRules =>
      Json.mkObj
        [ ("facts", stringsJson facts)
        , ("action", .str action)
        , ("contradiction", .str (contradictionKindName kind))
        , ("positiveRules", ruleRefsJson bundle positiveRules)
        , ("rejectedRules", ruleRefsJson bundle rejectedRules)
        ]
  | .incompatibleObligations facts left right leftRules rightRules index entry =>
      Json.mkObj
        [ ("facts", stringsJson facts)
        , ("leftAction", .str left)
        , ("rightAction", .str right)
        , ("leftRules", ruleRefsJson bundle leftRules)
        , ("rightRules", ruleRefsJson bundle rightRules)
        , ("entry", indexedRefJson .incompatibility index)
        , ("pair", Json.mkObj
            [("left", .str entry.left), ("right", .str entry.right)])
        ]
  | .infeasibleObligation facts action rules index entry =>
      Json.mkObj
        [ ("facts", stringsJson facts)
        , ("action", .str action)
        , ("rules", ruleRefsJson bundle rules)
        , ("entry", indexedRefJson .infeasibility index)
        , ("whenFacts", stringsJson entry.whenFacts)
        ]

private def findingToJson (bundle : Bundle String String)
    (finding : Finding String String) : Json :=
  Json.mkObj
    [ ("code", .str finding.code)
    , ("check", .str (checkName finding.check))
    , ("severity", .str (severityName finding.severity))
    , ("message", .str (findingMessage finding))
    , ("evidence", findingEvidenceJson bundle finding)
    ]

private def artifactMetadataJson (metadata : ArtifactMetadata) : Json :=
  Json.mkObj
    [ ("version", .str metadata.version)
    , ("notes", optionStringJson metadata.notes)
    , ("origin", optionStringJson metadata.origin)
    ]

private def metadataJson (metadata : Metadata) : Json :=
  Json.mkObj
    [ ("domain", .str metadata.domain)
    , ("artifacts", Json.mkObj
        [ ("rules", artifactMetadataJson metadata.rules)
        , ("incompatibilities", artifactMetadataJson metadata.incompatibilities)
        , ("infeasibilities", artifactMetadataJson metadata.infeasibilities)
        , ("exclusions", artifactMetadataJson metadata.exclusions)
        ])
    ]

private def checkJson (passed : Bool) : Json :=
  Json.mkObj [("passed", toJson passed)]

/-- Versioned, machine-readable projection of one bound verification result. -/
def reportToJson (result : VerificationResult) : Json :=
  let loaded := result.loaded
  let report := result.report
  Json.mkObj
    [ ("schemaVersion", .str report.schemaVersion)
    , ("status", .str (if report.passed then "passed" else "failed"))
    , ("input", metadataJson loaded.metadata)
    , ("summary", Json.mkObj
        [ ("statesChecked", toJson report.statesChecked)
        , ("findingCount", toJson report.findingCount)
        , ("findingsReturned", toJson report.findings.length)
        , ("truncated", toJson report.truncated)
        ])
    , ("checks", Json.mkObj
        [ ("wellFormed", checkJson report.wellFormed)
        , ("noContradiction", checkJson report.noContradiction)
        , ("noIncompatibleObligations",
            checkJson report.noIncompatibleObligations)
        , ("oughtImpliesCan", checkJson report.oughtImpliesCan)
        ])
    , ("findings", .arr
        (report.findings.map (findingToJson loaded.bundle)).toArray)
    ]

/-- Versioned JSON error envelope for artifact loading failures. -/
def loadErrorToJson (error : LoadError) : Json :=
  Json.mkObj
    [ ("schemaVersion", .str reportSchemaVersion)
    , ("status", .str "error")
    , ("error", Json.mkObj
        [ ("code", .str error.code.name)
        , ("artifact", .str error.artifact.name)
        , ("path", optionStringJson (error.path.map (·.toString)))
        , ("message", .str error.message)
        ])
    ]

/-- JSON error envelope for invalid command-line input. -/
def argumentErrorToJson (message : String) : Json :=
  Json.mkObj
    [ ("schemaVersion", .str reportSchemaVersion)
    , ("status", .str "error")
    , ("error", Json.mkObj
        [ ("code", .str "invalid_arguments")
        , ("artifact", .null)
        , ("path", .null)
        , ("message", .str message)
        ])
    ]

/-- JSON envelope for an unexpected failure outside the typed load boundary. -/
def internalErrorToJson (message : String) : Json :=
  Json.mkObj
    [ ("schemaVersion", .str reportSchemaVersion)
    , ("status", .str "error")
    , ("error", Json.mkObj
        [ ("code", .str "internal_error")
        , ("artifact", .null)
        , ("path", .null)
        , ("message", .str message)
        ])
    ]

def renderLoadError (error : LoadError) : String :=
  let location := (error.path.map (fun path => s!" '{path}'")).getD ""
  s!"{error.code.name}: {error.artifact.name}{location}: {error.message}"

private def renderFacts (facts : List String) : String :=
  "[" ++ String.intercalate ", " facts ++ "]"

private def renderRuleIds (rules : List (Rule String String)) : String :=
  let labels := rules.map (fun rule =>
    if rule.id.isEmpty then "<unnamed>" else rule.id)
  String.intercalate ", " labels

/-- Concise human projection; JSON remains the stable integration format. -/
def renderFinding : Finding String String → String
  | finding@(.contradictoryVerdicts facts _ _ positive rejected) =>
      s!"[{finding.code}] {findingMessage finding} state={renderFacts facts}; rules={renderRuleIds (positive ++ rejected)}"
  | finding@(.incompatibleObligations facts _ _ leftRules rightRules _ _) =>
      s!"[{finding.code}] {findingMessage finding} state={renderFacts facts}; rules={renderRuleIds (leftRules ++ rightRules)}"
  | finding@(.infeasibleObligation facts _ rules _ _) =>
      s!"[{finding.code}] {findingMessage finding} state={renderFacts facts}; rules={renderRuleIds rules}"
  | finding => s!"[{finding.code}] {findingMessage finding}"

end MatCli.Artifacts
