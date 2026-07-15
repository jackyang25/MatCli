/-
  MatCli verifier CLI.

  The CLI is deliberately thin: resolve paths, load one bundle, call the pure
  verified entry point, and render its report.
-/
import MatCli
import MatCli.Artifacts

open MatCli.Artifacts
open MatCli.Verification

def examplePaths : Paths :=
  { rules := "data/example/rules.json"
    incompatibilities := "data/example/incompatible.json"
    infeasibilities := "data/example/infeasible.json"
    exclusions := some "data/example/fact-exclusions.json" }

def usage : String :=
"matcli-verify - verify a finite rule-system contract.

USAGE:
  matcli-verify --rules R --incompat I --infeasible F [--exclusions E]
  matcli-verify --example
  matcli-verify --help

OPTIONS:
  --rules       R   ruleset JSON                       (required)
  --incompat    I   incompatibility-table JSON         (required)
  --infeasible  F   infeasibility-table JSON           (required)
  --exclusions  E   fact-exclusions JSON               (optional)
  --example         verify the bundled example
  --help, -h        show this help

The verifier checks structural integrity and all three safety requirements for
every exclusion-valid combination of declared facts."

structure Opts where
  rules : Option System.FilePath := none
  incompatibilities : Option System.FilePath := none
  infeasibilities : Option System.FilePath := none
  exclusions : Option System.FilePath := none
  useExample : Bool := false
  help : Bool := false

def parseArgs : List String → Except String Opts
  | [] => .ok {}
  | "--help" :: _ | "-h" :: _ => .ok { help := true }
  | "--example" :: rest => do
      let opts ← parseArgs rest
      pure { opts with useExample := true }
  | "--rules" :: value :: rest => do
      let opts ← parseArgs rest
      pure { opts with rules := some value }
  | "--incompat" :: value :: rest => do
      let opts ← parseArgs rest
      pure { opts with incompatibilities := some value }
  | "--infeasible" :: value :: rest => do
      let opts ← parseArgs rest
      pure { opts with infeasibilities := some value }
  | "--exclusions" :: value :: rest => do
      let opts ← parseArgs rest
      pure { opts with exclusions := some value }
  | flag :: [] => .error s!"missing value for or unknown option '{flag}'"
  | option :: _ => .error s!"unknown option '{option}'"

def resolvePaths (opts : Opts) : Except String Paths :=
  if opts.useExample then
    if opts.rules.isSome || opts.incompatibilities.isSome ||
        opts.infeasibilities.isSome || opts.exclusions.isSome then
      .error "--example cannot be combined with artifact paths"
    else
      .ok examplePaths
  else
    match opts.rules, opts.incompatibilities, opts.infeasibilities with
    | some rules, some incompatibilities, some infeasibilities =>
        let paths : Paths :=
          { rules := rules
            incompatibilities := incompatibilities
            infeasibilities := infeasibilities
            exclusions := opts.exclusions }
        .ok paths
    | _, _, _ =>
        .error "--rules, --incompat, and --infeasible are required"

def status (passed : Bool) : String :=
  if passed then "PASS" else "FAIL"

def runVerification (paths : Paths) : IO UInt32 := do
  let loaded ← loadBundle paths
  let report := verify loaded.bundle

  IO.println s!"{status report.wellFormed} well_formed"
  IO.println s!"{status report.noContradiction} no_contradictory_verdicts"
  IO.println s!"{status report.noIncompatibleObligations} no_incompatible_obligations"
  IO.println s!"{status report.oughtImpliesCan} ought_implies_can"

  let passed := report.passed
  IO.println s!"{if passed then "OK" else "FAIL"}: checked {report.statesChecked} admissible states (ruleset {loaded.metadata.domain} v{loaded.metadata.version})."

  if passed then
    pure 0
  else if report.wellFormed then
    pure 1
  else
    pure 3

def main (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error message =>
      IO.eprintln s!"error: {message}\n\n{usage}"
      pure 2
  | .ok opts =>
      if opts.help || args.isEmpty then
        IO.println usage
        pure (if args.isEmpty then 2 else 0)
      else
        match resolvePaths opts with
        | .error message =>
            IO.eprintln s!"error: {message}\n\n{usage}"
            pure 2
        | .ok paths =>
            try
              runVerification paths
            catch error =>
              IO.eprintln s!"error: {error}"
              pure 3
