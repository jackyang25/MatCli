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

/-- The input artifact responsible for a load error or metadata record. -/
inductive ArtifactKind where
  | rules
  | incompatibilities
  | infeasibilities
  | exclusions
deriving DecidableEq, Repr

def Paths.pathFor (paths : Paths) : ArtifactKind → Option System.FilePath
  | .rules => some paths.rules
  | .incompatibilities => some paths.incompatibilities
  | .infeasibilities => some paths.infeasibilities
  | .exclusions => paths.exclusions

def ArtifactKind.name : ArtifactKind → String
  | .rules => "rules"
  | .incompatibilities => "incompatibilities"
  | .infeasibilities => "infeasibilities"
  | .exclusions => "exclusions"

/-- Stable categories for failures at the external artifact boundary. -/
inductive LoadErrorCode where
  | read
  | jsonSyntax
  | jsonSchema
  | unsupportedVersion
  | artifactValue
deriving DecidableEq, Repr

def LoadErrorCode.name : LoadErrorCode → String
  | .read => "artifact_read_error"
  | .jsonSyntax => "json_syntax_error"
  | .jsonSchema => "json_schema_error"
  | .unsupportedVersion => "unsupported_artifact_version"
  | .artifactValue => "artifact_value_error"

/-- A typed, display-independent artifact load failure. -/
structure LoadError where
  code : LoadErrorCode
  artifact : ArtifactKind
  path : Option System.FilePath
  message : String
deriving Repr

/-- Pure conversion failure before filesystem context is attached. -/
structure ConversionError where
  code : LoadErrorCode
  artifact : ArtifactKind
  message : String
deriving Repr

/-- Non-semantic metadata retained from one artifact. -/
structure ArtifactMetadata where
  version : String
  notes : Option String := none
  origin : Option String := none
deriving Repr

/-- All non-semantic input metadata retained for reporting. -/
structure Metadata where
  domain : String
  rules : ArtifactMetadata
  incompatibilities : ArtifactMetadata
  infeasibilities : ArtifactMetadata
  exclusions : ArtifactMetadata
deriving Repr

/-- A loaded verification bundle and its display metadata. -/
structure LoadedBundle where
  metadata : Metadata
  bundle : Verification.Bundle String String

private def Metadata.withPaths (metadata : Metadata) (paths : Paths) : Metadata :=
  { metadata with
    rules := { metadata.rules with origin := some paths.rules.toString }
    incompatibilities :=
      { metadata.incompatibilities with
        origin := some paths.incompatibilities.toString }
    infeasibilities :=
      { metadata.infeasibilities with
        origin := some paths.infeasibilities.toString }
    exclusions :=
      { metadata.exclusions with origin := paths.exclusions.map (·.toString) } }

private def parseJsonFile (α : Type) [FromJson α]
    (artifact : ArtifactKind) (path : System.FilePath) :
    IO (Except LoadError α) := do
  let source : Except LoadError String ← try
      pure (Except.ok (← IO.FS.readFile path))
    catch error =>
      pure (Except.error
        { code := .read
          artifact := artifact
          path := some path
          message := error.toString })
  match source with
  | .error error => pure (.error error)
  | .ok contents =>
      match Json.parse contents with
      | .error message =>
          pure (.error
            { code := .jsonSyntax
              artifact := artifact
              path := some path
              message := message })
      | .ok json =>
          match fromJson? json with
          | .error message =>
              pure (.error
                { code := .jsonSchema
                  artifact := artifact
                  path := some path
                  message := message })
          | .ok value => pure (.ok value)

def verdictFromJson (verdict : VerdictJson) : Except String (Verdict String) :=
  match verdict.kind with
  | "Obligated" => .ok (.Obligated verdict.action)
  | "Allowed" => .ok (.Allowed verdict.action)
  | "Disallowed" => .ok (.Disallowed verdict.action)
  | "Rejected" => .ok (.Rejected verdict.action)
  | other => .error s!"unknown verdict kind '{other}'"

def ruleFromJson (rule : RuleJson) : Except String (Rule String String) := do
  let verdict ← (verdictFromJson rule.out).mapError (fun message =>
    s!"rule '{rule.id}': {message}")
  pure
    { id := rule.id
      source := rule.source
      premises := rule.premises
      out := verdict }

private def requireVersion (artifact : ArtifactKind)
    (version : String) : Except ConversionError Unit :=
  if version = artifactSchemaVersion then
    .ok ()
  else
    .error
      { code := .unsupportedVersion
        artifact := artifact
        message :=
          s!"unsupported version '{version}'; expected '{artifactSchemaVersion}'" }

private def firstDuplicate? : List String → Option String
  | [] => none
  | value :: rest =>
      if value ∈ rest then some value else firstDuplicate? rest

/-- Convert parsed artifacts into the single semantic verification value. -/
def buildBundle
    (ruleset : RulesetJson)
    (incompatibilities : IncompatibilityJson)
    (infeasibilities : InfeasibilityJson)
    (exclusions : FactExclusionsJson) : Except ConversionError LoadedBundle := do
  requireVersion .rules ruleset.version
  requireVersion .incompatibilities incompatibilities.version
  requireVersion .infeasibilities infeasibilities.version
  requireVersion .exclusions exclusions.version
  if ruleset.rules.any (fun rule => rule.id.isEmpty) then
    throw
      { code := .artifactValue
        artifact := .rules
        message := "rule IDs must be nonempty" }
  match firstDuplicate? (ruleset.rules.map (·.id)) with
  | some id =>
      throw
        { code := .artifactValue
          artifact := .rules
          message := s!"duplicate rule ID '{id}'" }
  | none => pure ()
  let rules ← ruleset.rules.mapM (fun rule =>
    (ruleFromJson rule).mapError (fun message =>
      { code := .artifactValue, artifact := .rules, message := message }))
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
    { metadata :=
        { domain := ruleset.domain
          rules := { version := ruleset.version, notes := ruleset.notes }
          incompatibilities :=
            { version := incompatibilities.version
              notes := incompatibilities.notes }
          infeasibilities :=
            { version := infeasibilities.version
              notes := infeasibilities.notes }
          exclusions :=
            { version := exclusions.version, notes := exclusions.notes } }
      bundle := bundle }

/--
Load all artifacts through one IO entry point. Expected boundary failures are
returned as data; callers never need to decode exception strings.
-/
def loadBundle (paths : Paths) : IO (Except LoadError LoadedBundle) :=
  ExceptT.run do
    let ruleset ← ExceptT.mk <|
      parseJsonFile RulesetJson .rules paths.rules
    let incompatibilities ← ExceptT.mk <|
      parseJsonFile IncompatibilityJson .incompatibilities paths.incompatibilities
    let infeasibilities ← ExceptT.mk <|
      parseJsonFile InfeasibilityJson .infeasibilities paths.infeasibilities
    let exclusions ←
      match paths.exclusions with
      | some path => ExceptT.mk <| parseJsonFile FactExclusionsJson .exclusions path
      | none => pure ({ version := artifactSchemaVersion } : FactExclusionsJson)
    match buildBundle ruleset incompatibilities infeasibilities exclusions with
    | .ok loaded => pure { loaded with metadata := loaded.metadata.withPaths paths }
    | .error error =>
        throw
          { code := error.code
            artifact := error.artifact
            path := paths.pathFor error.artifact
            message := error.message }

end MatCli.Artifacts
