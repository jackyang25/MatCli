/-
  MatCli.Runtime.ActionAlgebraLoader

  Build/load a Bool-backed action algebra (`ActionAlgebraB`) from JSON artifacts.

  This lives in `Runtime` so the artifacts layer (`MatCli.Artifacts.*`) stays
  independent of the executable checker.
-/

import MatCli.Artifacts.ActionAlgebraLoader
import MatCli.Runtime.ActionAlgebraB
import MatCli.Runtime.BoolUtils

namespace MatCli.Runtime

open MatCli.Artifacts
open MatCli.Types

def incompatB (pairs : List IncompatPairJson) (a b : String) : Bool :=
  pairs.any (fun p => decide ((p.a = a ∧ p.b = b) ∨ (p.a = b ∧ p.b = a)))

def infeasibleB (entries : List InfeasibleEntryJson) (a : String) (F : FactSet String) : Bool :=
  entries.any (fun e =>
    decide (e.action = a) && (subsetB e.premises F)
  )

def buildActionAlgebraB (inc : IncompatibilityJson) (infeas : InfeasibilityJson) : ActionAlgebraB String String :=
  { Incompatible := incompatB inc.pairs
    Infeasible := infeasibleB infeas.entries
  }

def loadActionAlgebraB (incompatPath infeasPath : System.FilePath) : IO (ActionAlgebraB String String) := do
  let inc ← MatCli.Artifacts.loadIncompatibility incompatPath
  let infeas ← MatCli.Artifacts.loadInfeasibility infeasPath
  pure <| buildActionAlgebraB inc infeas

end MatCli.Runtime
