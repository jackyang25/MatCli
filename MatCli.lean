-- MatCli: A verified clinical hypergraph decision support kernel.
-- This module serves as the library root and imports all submodules.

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
import MatCli.Invariants.InvariantChecker

-- Layer 4: Authoring Contract
import MatCli.Authoring.EntryPaths
import MatCli.Authoring.ConflictDetection
import MatCli.Authoring.OptionGeneration

-- Layer 5: Certificate checking
import MatCli.Certificate.CertificateCheck
