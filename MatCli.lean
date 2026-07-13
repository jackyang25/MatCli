-- MatCli: a formally verified kernel for rule-based decision systems.
--
-- Library root. Importing `MatCli` gives the trusted kernel ONLY -- pure,
-- no IO, sound by construction: Types, Derivation, Invariants, Certificate.
--
-- Optional layers are separate imports:
--   import MatCli.Authoring   -- rule-authoring analysis (conflicts, options)
--   import MatCli.Artifacts   -- JSON schema + loaders (IO)
--   import MatCli.Runtime     -- Bool-backed checkers + soundness bridges (IO)

-- Layer 1: Types
import MatCli.Types.FactSet
import MatCli.Types.Verdict
import MatCli.Types.Rule
import MatCli.Types.ActionAlgebra
import MatCli.Types.FactConstraints

-- Layer 2: Derivation
import MatCli.Derivation.Firing
import MatCli.Derivation.Specificity
import MatCli.Derivation.Derive

-- Layer 3: Invariants
import MatCli.Invariants.NoContradiction
import MatCli.Invariants.NoIncompatible
import MatCli.Invariants.OughtImpliesCan
import MatCli.Invariants.InvariantSpec

-- Layer 4: Certificate checking
import MatCli.Certificate.CertificateCheck
