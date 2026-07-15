/-
  MatCli.Artifacts.Schema

  Data format definitions for versioned data artifacts
  (rules, incompatibility tables, infeasibility tables, fact exclusion groups).
-/

import Lean.Data.Json

namespace MatCli.Artifacts

open Lean

/-- Artifact schema version accepted by the current loader. -/
def artifactSchemaVersion : String := "1.0"

/-!
These schema types define the JSON artifact formats under `data/`.

The external format uses string identifiers. `Artifacts.Bundle` converts these
records once into the generic, typed verification contract.
-/

structure VerdictJson where
  kind : String
  action : String
deriving FromJson, Repr

structure RuleJson where
  id : String
  premises : List String
  out : VerdictJson
  source : Option String := none
deriving FromJson, Repr

structure RulesetJson where
  version : String
  domain : String
  facts : List String := []
  actions : List String := []
  rules : List RuleJson := []
  notes : Option String := none
deriving FromJson, Repr

structure IncompatPairJson where
  a : String
  b : String
deriving FromJson, Repr

structure IncompatibilityJson where
  version : String
  pairs : List IncompatPairJson := []
  notes : Option String := none
deriving FromJson, Repr

structure InfeasibleEntryJson where
  action : String
  premises : List String := []
deriving FromJson, Repr

structure InfeasibilityJson where
  version : String
  entries : List InfeasibleEntryJson := []
  notes : Option String := none
deriving FromJson, Repr

structure FactExclusionGroupJson where
  facts : List String := []
deriving FromJson, Repr

structure FactExclusionsJson where
  version : String
  groups : List FactExclusionGroupJson := []
  notes : Option String := none
deriving FromJson, Repr

end MatCli.Artifacts
