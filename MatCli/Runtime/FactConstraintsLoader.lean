/-
  MatCli.Runtime.FactConstraintsLoader

  Build a Bool-backed FactConstraintsB from JSON artifacts.
-/
import MatCli.Artifacts.FactConstraintsLoader
import MatCli.Runtime.FactConstraintsB

namespace MatCli.Runtime

open MatCli.Artifacts

def buildFactConstraintsB (fe : FactExclusionsJson) : FactConstraintsB String :=
  { exclusionGroups := fe.groups.map (fun g => g.facts) }

def loadFactConstraintsB (path : System.FilePath) : IO (FactConstraintsB String) := do
  let fe ← MatCli.Artifacts.loadFactExclusions path
  pure <| buildFactConstraintsB fe

end MatCli.Runtime
