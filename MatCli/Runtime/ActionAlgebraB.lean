/-
  MatCli.Runtime.ActionAlgebraB

  Bool-backed action algebra for executable checking.

  The kernel uses `Prop`-valued relations (`MatCli.Types.ActionAlgebra`); for running
  executable checks we use this `Bool` version.
-/

import MatCli.Types.FactSet

namespace MatCli.Runtime

universe u v

/-- Bool-backed action algebra interface for runtime checking. -/
structure ActionAlgebraB (Fact : Type u) (Action : Type v) where
  Incompatible : Action -> Action -> Bool
  Infeasible : Action -> MatCli.Types.FactSet Fact -> Bool

end MatCli.Runtime
