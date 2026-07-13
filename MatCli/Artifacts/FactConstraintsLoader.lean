/-
  MatCli.Artifacts.FactConstraintsLoader

  Load fact exclusion groups from versioned JSON data.
-/
import MatCli.Artifacts.RulesetLoader
import MatCli.Artifacts.Schema
import MatCli.Types.FactConstraints

namespace MatCli.Artifacts

open MatCli.Types

def loadFactExclusions (path : System.FilePath) : IO FactExclusionsJson :=
  parseJsonFile FactExclusionsJson path

def buildFactConstraints (fe : FactExclusionsJson) : FactConstraints String :=
  { exclusionGroups := fe.groups.map (fun g => g.facts) }

def loadFactConstraints (path : System.FilePath) : IO (FactConstraints String) := do
  let fe ← loadFactExclusions path
  pure <| buildFactConstraints fe

end MatCli.Artifacts
