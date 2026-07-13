/-
  VerifyMain

  CLI entry point: check a ruleset against the kernel safety invariants.

  Usage:
    matcli-verify --rules R --incompat I --infeasible F [--exclusions E]
    matcli-verify --example
    matcli-verify --help

  Output (stdout, one line per invariant):
    PASS no_contradictory_verdicts
    PASS no_incompatible_obligations
    FAIL ought_implies_can

  Exits nonzero if any invariant fails (suitable for CI gating).
-/
import MatCli.Artifacts.RulesetLoader
import MatCli.Artifacts.Validate
import MatCli.Runtime.Verifier
import MatCli.Runtime.InvariantChecks
import MatCli.Runtime.ActionAlgebraLoader
import MatCli.Runtime.FactConstraintsB
import MatCli.Runtime.FactConstraintsLoader

open MatCli.Artifacts
open MatCli.Runtime

/-- Paths to the bundled, domain-neutral sample artifacts (`--example`). -/
def examplePaths : System.FilePath × System.FilePath × System.FilePath × System.FilePath :=
  ( "data/example/rules.json"
  , "data/example/incompatible.json"
  , "data/example/infeasible.json"
  , "data/example/fact-exclusions.json" )

def usage : String :=
"matcli-verify — check a ruleset against the kernel safety invariants.

USAGE:
  matcli-verify --rules R --incompat I --infeasible F [--exclusions E]
  matcli-verify --example
  matcli-verify --help

OPTIONS:
  --rules       R   ruleset JSON                       (required)
  --incompat    I   incompatibility-table JSON         (required)
  --infeasible  F   infeasibility-table JSON           (required)
  --exclusions  E   fact-exclusions JSON               (optional)
  --example         run the bundled neutral sample under data/example/
  --help, -h        show this help

Prints one PASS/FAIL line per invariant; exits nonzero if any fails."

structure Opts where
  rules : Option System.FilePath := none
  incompat : Option System.FilePath := none
  infeasible : Option System.FilePath := none
  exclusions : Option System.FilePath := none
  useExample : Bool := false
  help : Bool := false

/-- Parse argv into `Opts`, or return an error message. -/
def parseArgs : List String → Except String Opts
  | [] => .ok {}
  | "--help" :: _ | "-h" :: _ => .ok { help := true }
  | "--example" :: rest => do let o ← parseArgs rest; .ok { o with useExample := true }
  | "--rules" :: v :: rest => do let o ← parseArgs rest; .ok { o with rules := some v }
  | "--incompat" :: v :: rest => do let o ← parseArgs rest; .ok { o with incompat := some v }
  | "--infeasible" :: v :: rest => do let o ← parseArgs rest; .ok { o with infeasible := some v }
  | "--exclusions" :: v :: rest => do let o ← parseArgs rest; .ok { o with exclusions := some v }
  | flag :: [] => .error s!"missing value for '{flag}' (or unknown flag)"
  | other :: _ => .error s!"unknown argument: '{other}'"

/-- Resolve parsed options into concrete artifact paths. -/
def resolvePaths (o : Opts) :
    Except String (System.FilePath × System.FilePath × System.FilePath × Option System.FilePath) :=
  if o.useExample then
    if o.rules.isSome || o.incompat.isSome || o.infeasible.isSome || o.exclusions.isSome then
      .error "--example cannot be combined with --rules/--incompat/--infeasible/--exclusions"
    else
      let (r, i, f, e) := examplePaths
      .ok (r, i, f, some e)
  else
    match o.rules, o.incompat, o.infeasible with
    | some r, some i, some f => .ok (r, i, f, o.exclusions)
    | _, _, _ =>
      .error "missing required arguments: --rules, --incompat and --infeasible are all required (or use --example)"

/-- Parse the artifacts and return well-formedness errors (empty means well-formed). -/
def validateArtifacts
    (rulesPath incompatPath infeasPath : System.FilePath)
    (exclusionsPath : Option System.FilePath) : IO (List String) := do
  let rs ← parseJsonFile RulesetJson rulesPath
  let inc ← parseJsonFile IncompatibilityJson incompatPath
  let inf ← parseJsonFile InfeasibilityJson infeasPath
  let fe : FactExclusionsJson ← do
    match exclusionsPath with
    | some p =>
      let found ← p.pathExists
      if found then parseJsonFile FactExclusionsJson p else pure { groups := [] }
    | none => pure { groups := [] }
  pure (MatCli.Artifacts.validateAll rs inc inf fe)

/-- Run the three invariant checks over the resolved artifacts. -/
def runVerification
    (rulesPath incompatPath infeasPath : System.FilePath)
    (exclusionsPath : Option System.FilePath) : IO UInt32 := do
  let (rsMeta, rules) ← loadRuleset rulesPath
  let algB ← MatCli.Runtime.loadActionAlgebraB incompatPath infeasPath

  let fcB : FactConstraintsB String ← do
    match exclusionsPath with
    | some p =>
      let found ← p.pathExists
      if found then MatCli.Runtime.loadFactConstraintsB p
      else pure { exclusionGroups := [] }
    | none => pure { exclusionGroups := [] }

  let actions := rsMeta.actions

  let rawFactSets : List (List String) :=
    rules.map (fun r => r.premises)

  let factSets := rawFactSets.filter (fun F => validFactSetB fcB F)

  let excluded := rawFactSets.length - factSets.length

  let noContra := factSets.all (fun F =>
    let D := derived rules F
    MatCli.Runtime.noContradictionB actions D
  )
  let noIncompat := factSets.all (fun F =>
    let D := derived rules F
    MatCli.Runtime.noIncompatibleObligationsB algB actions D
  )
  let oughtCan := factSets.all (fun F =>
    let D := derived rules F
    MatCli.Runtime.oughtImpliesCanB algB actions F D
  )

  IO.println s!"{if noContra then "PASS" else "FAIL"} no_contradictory_verdicts"
  IO.println s!"{if noIncompat then "PASS" else "FAIL"} no_incompatible_obligations"
  IO.println s!"{if oughtCan then "PASS" else "FAIL"} ought_implies_can"

  let ok := noContra && noIncompat && oughtCan
  IO.println s!"{if ok then "OK" else "FAIL"}: invariants checked for {factSets.length} fact-sets ({excluded} excluded by constraints) (ruleset {rsMeta.domain} v{rsMeta.version})."

  pure (if ok then 0 else 1)

def main (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error msg => do
    IO.eprintln s!"error: {msg}\n"
    IO.eprintln usage
    pure 2
  | .ok o =>
    if o.help || args.isEmpty then
      IO.println usage
      pure (if args.isEmpty then 2 else 0)
    else
      match resolvePaths o with
      | .error msg => do
        IO.eprintln s!"error: {msg}\n"
        IO.eprintln usage
        pure 2
      | .ok (r, i, f, e) => do
        let errs ← validateArtifacts r i f e
        if errs.isEmpty then
          runVerification r i f e
        else do
          IO.eprintln s!"error: artifacts are not well-formed ({errs.length} problem(s)):"
          for msg in errs do
            IO.eprintln s!"  - {msg}"
          pure 3
