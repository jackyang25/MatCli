/-
  VerifyScript

  Runs the bundled `--example` verification inside the Lean evaluator (via
  `#eval`). This is a fallback for environments where invoking the native
  `lake exe matcli-verify` binary is inconvenient (e.g. some macOS dyld
  setups). The native executable is the primary entry point; prefer:

    lake exe matcli-verify --example
-/
import VerifyMain

def run : IO Unit := do
  let code ← main ["--example"]
  if code = 0 then
    pure ()
  else
    throw <| IO.userError "artifact verification failed"

#eval! run
