-- MatCli: a verified finite-rule-system package.
--
-- `import MatCli` provides the pure model, executable verifier, unified
-- contract, and its correctness theorem. JSON/IO integration is available via
-- `import MatCli.Artifacts`.

import MatCli.Types.FactSet
import MatCli.Types.Verdict
import MatCli.Types.Rule
import MatCli.Types.FactConstraints

import MatCli.Derivation.Firing
import MatCli.Derivation.Specificity
import MatCli.Derivation.Derive

import MatCli.Verification.Contract
import MatCli.Verification.Diagnostics
import MatCli.Verification.Checker
import MatCli.Verification.Soundness
import MatCli.Verification.DiagnosticSoundness
