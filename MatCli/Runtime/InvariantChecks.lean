/-
  MatCli.Runtime.InvariantChecks

  Bool invariant checks over derived verdicts.
-/
import MatCli.Runtime.BoolUtils
import MatCli.Runtime.ActionAlgebraB
import MatCli.Types.FactSet
import MatCli.Types.Verdict

namespace MatCli.Runtime

open MatCli.Types

universe u v
variable {Fact : Type u} {Action : Type v} [DecidableEq Fact] [DecidableEq Action]

def noContradictionB (actions : List Action) (D : List (Verdict Action)) : Bool :=
  actions.all (fun a =>
    !(memB (.Obligated a) D && memB (.Rejected a) D) &&
    !(memB (.Allowed a) D && memB (.Rejected a) D)
  )

def noIncompatibleObligationsB (alg : ActionAlgebraB Fact Action) (actions : List Action) (D : List (Verdict Action)) : Bool :=
  let obligated := actions.filter (fun a => memB (.Obligated a) D)
  !(obligated.any (fun a =>
    obligated.any (fun b =>
      alg.Incompatible a b
    )
  ))

def oughtImpliesCanB (alg : ActionAlgebraB Fact Action) (actions : List Action) (F : FactSet Fact) (D : List (Verdict Action)) : Bool :=
  actions.all (fun a =>
    if memB (.Obligated a) D then !(alg.Infeasible a F) else true
  )

end MatCli.Runtime
