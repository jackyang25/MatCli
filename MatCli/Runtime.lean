/-
  MatCli.Runtime

  Optional runtime layer: executable (Bool) checker and soundness bridges.

  This is intentionally *not* imported by `MatCli.lean` so the core library
  remains pure and reusable.
-/

import MatCli.Runtime.BoolUtils
import MatCli.Runtime.ActionAlgebraB
import MatCli.Runtime.ActionAlgebraLoader
import MatCli.Runtime.FactConstraintsB
import MatCli.Runtime.FactConstraintsLoader
import MatCli.Runtime.Verifier
import MatCli.Runtime.InvariantChecks
import MatCli.Runtime.Soundness
